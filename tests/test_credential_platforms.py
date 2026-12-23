"""System credentials. Only an explicit opt-in touches the host vault."""

from concurrent.futures import ThreadPoolExecutor
import ctypes as c
import json
import os
from pathlib import Path
import secrets
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from tenon_runtime import connections, credentials, wincred
from tenon_runtime.codex import CredentialError
from tenon_runtime.state import RunError


class VaultCase(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name)
        self.config = dict(
            id=secrets.token_hex(8),
            provider="openai",
            base_url="http://127.0.0.1:12345",
            key_id=secrets.token_hex(16),
        )
        self.save(self.config)

    def save(self, *rows):
        (self.home / "connections.json").write_text(json.dumps(dict(connections=rows)), encoding="utf-8")

    def vault(self, op, key=None, *, config=None):
        row = config or self.config
        return credentials.access(row["key_id"], op, key, row, self.home)

    @patch("tenon_runtime.role_models.codex_options", return_value=(["demo"], {}))
    def roundtrip(self, options):
        home = self.home / "isolated"
        base = dict(name="test", provider="openai", base_url=self.config["base_url"], models=["sample"])

        def call(action, version, **kwargs):
            return connections.dispatch(home, dict(action=action, version=version, **kwargs))

        def check(model, expected):
            row = connections.resolve(home, model)
            with ThreadPoolExecutor(4) as pool:
                self.assertTrue(all(pool.map(lambda _: connections.secret(home, row) == expected, range(4))))
            self.assertFalse(expected in (home / "connections.json").read_text(encoding="utf-8"))
            return row

        original = secrets.token_hex(24)
        try:
            result = call("save", 0, connection=dict(base, key=original))
        except RunError as exc:
            if sys.platform == "win32" and str(exc) == CredentialError.WINDOWS_SESSION:
                self.skipTest(CredentialError.WINDOWS_SESSION)
            raise
        ident = result["connections"][0]["id"]
        try:
            model = f"api:{ident}:sample"
            prior = check(model, original)
            replacement = secrets.token_hex(24)
            call("save", 1, connection=dict(base, id=ident, key=replacement))
            with self.assertRaises(RunError):
                connections.secret(home, prior)
            current = check(model, replacement)
            revoked = call("revoke", 2, id=ident)["connections"][0]
            self.assertFalse(revoked["has_key"])
            with self.assertRaises(RunError):
                connections.secret(home, current)
            with self.assertRaises(RunError):
                connections.secret(home, connections.resolve(home, model))
        finally:
            call("delete", connections.public(home)["version"], id=ident)


class WindowsAPI(VaultCase):
    """Exercise the Win32 ABI with an in-memory provider on every platform."""

    def setUp(self):
        super().setUp()
        self.items = {}
        self.reads = {}
        for p in (
            patch.object(sys, "platform", "win32"),
            patch.object(wincred, "_api", return_value=self),
            patch.object(wincred, "_last_error", return_value=1168),
        ):
            p.start()
            self.addCleanup(p.stop)

    test_four_workers_replace_and_revoke = VaultCase.roundtrip

    def CredWriteW(self, data, flags):
        item = data._obj
        self.assertEqual((flags, item.Type, item.Persist), (0, 1, 2))
        self.items[item.TargetName] = c.string_at(item.CredentialBlob, item.CredentialBlobSize)
        return 1

    def CredReadW(self, target, kind, flags, out):
        if target not in self.items:
            return 0
        data = self.items[target]
        buf = c.create_string_buffer(data)
        item = wincred._Credential(CredentialBlob=c.addressof(buf), CredentialBlobSize=len(data))
        self.reads[c.addressof(item)] = (buf, item)
        c.cast(out, c.POINTER(c.POINTER(wincred._Credential)))[0] = c.pointer(item)
        return 1

    def CredFree(self, ptr):
        buf, _ = self.reads.pop(c.addressof(ptr.contents))
        self.assertFalse(any(buf.raw))

    def CredDeleteW(self, target, kind, flags):
        return self.items.pop(target, None) is not None

    @patch("tenon_runtime.role_models.codex_options", return_value=(["demo"], {}))
    def test_no_logon_session(self, options):
        home = self.home / "isolated"
        path = home / "connections.json"
        key = secrets.token_hex(24)
        base = dict(name="test", provider="openai", base_url=self.config["base_url"], models=["sample"])
        wincred._last_error.return_value = 1312

        def save(version, key, **kwargs):
            data = dict(action="save", version=version, connection=dict(base, key=key, **kwargs))
            return connections.dispatch(home, data)

        with patch.object(self, "CredWriteW", return_value=0):
            with self.assertRaisesRegex(RunError, "Windows 桌面") as err:
                save(0, key)
            self.assertNotIn(key, str(err.exception))
            self.assertFalse(path.exists())

        ident = save(0, key)["connections"][0]["id"]
        row = connections.resolve(home, f"api:{ident}:sample")
        original = path.read_bytes()
        with patch.object(self, "CredReadW", return_value=0):
            with self.assertRaises(RunError) as err:
                connections.secret(home, row)
            self.assertEqual(CredentialError(str(err.exception)).message, CredentialError.WINDOWS_SESSION)
            self.assertNotIn(key, CredentialError(str(err.exception) + key).message)
        with patch.object(self, "CredWriteW", return_value=0):
            with self.assertRaisesRegex(RunError, "Windows 桌面"):
                save(1, secrets.token_hex(24), id=ident)
        with patch.object(self, "CredDeleteW", return_value=0):
            with self.assertRaisesRegex(RunError, "Windows 桌面"):
                connections.dispatch(home, dict(action="delete", version=1, id=ident))
            self.assertEqual(path.read_bytes(), original)
            self.assertTrue(connections.secret(home, row) == key)
            result = connections.dispatch(home, dict(action="revoke", version=1, id=ident))
            self.assertTrue(result["remove_failed"])
            self.assertFalse(result["connections"][0]["has_key"])
            with self.assertRaises(RunError):
                connections.secret(home, row)

    def test_binding_and_revoke(self):
        self.vault("set", "abc123")
        (name,) = self.items
        self.assertNotIn("abc123", name)
        self.assertEqual(self.vault("get"), "abc123")
        self.assertIsNone(self.vault("authorize"))
        for changes in (dict(base_url="http://127.0.0.1:9999"), dict(provider="other"), dict(id="other")):
            edited = dict(self.config, **changes)
            self.save(edited)
            with self.assertRaises(RunError):
                self.vault("get", config=edited)
        self.save()
        with self.assertRaises(RunError):
            self.vault("get")
        self.assertIn(name, self.items)
        self.save(self.config)
        self.vault("delete")
        self.vault("delete")
        with self.assertRaises(RunError):
            self.vault("get")
        self.assertFalse(self.reads)

    def test_size_and_invalid_native_data(self):
        with self.assertRaisesRegex(RunError, "2560"):
            self.vault("set", "x" * 2561)
        self.assertFalse(self.items)
        self.vault("set", "x" * 2560)
        self.assertEqual(len(self.vault("get")), 2560)
        self.items[next(iter(self.items))] = b"bad\x00data"
        with self.assertRaises(RunError) as exc:
            self.vault("get")
        self.assertNotIn("bad", str(exc.exception))
        self.assertFalse(self.reads)


@patch.object(sys, "platform", "linux")
@patch.object(credentials.shutil, "which", return_value="/usr/bin/secret-tool")
class SecretService(VaultCase):
    @patch.object(credentials.subprocess, "run")
    def test_search_and_explicit_migration(self, run, which):
        run.return_value.stdout = "label = Tenon API\nsecret = legacy-key\n"
        with self.assertRaises(RunError):
            self.vault("get")
        args = run.call_args.args[0]
        self.assertEqual(args[1], "search")
        self.assertNotIn("--unlock", args)
        self.assertIsNone(self.vault("authorize"))
        self.assertIn("--unlock", run.call_args_list[-2].args[0])
        value = run.call_args.kwargs["input"]
        self.assertTrue(value.endswith(" legacy-key"))
        self.assertNotIn("legacy-key", str(run.call_args.args))
        run.return_value.stdout = f"label = Tenon API\nsecret = {value}\n"
        self.assertEqual(self.vault("get"), "legacy-key")
        self.config["base_url"] += "/changed"
        self.save(self.config)
        with self.assertRaises(RunError):
            self.vault("authorize")
        with self.assertRaises(RunError):
            self.vault("get")

    @patch.object(credentials.subprocess, "run")
    def test_deleted_outside_tenon_and_locked(self, run, which):
        missing = subprocess.CalledProcessError(1, "clear")
        for output in ("", "[item]\nlabel = Tenon API\n"):
            run.side_effect = [missing, subprocess.CompletedProcess([], 0, stdout=output)]
            if output:
                with self.assertRaises(RunError):
                    self.vault("delete")
            else:
                self.assertIsNone(self.vault("delete"))
            self.assertEqual(run.call_args.args[0][1:3], ["search", "--all"])

    @patch.object(credentials.subprocess, "run")
    def test_redacted_failure(self, run, which):
        run.side_effect = subprocess.CalledProcessError(1, "sensitive-data")
        with self.assertRaises(RunError) as err:
            self.vault("set", "sensitive-data")
        self.assertNotIn("sensitive-data", str(err.exception))
        self.assertNotIn("sensitive-data", str(run.call_args.args))
        self.assertNotIn("sensitive-data", (self.home / "connections.json").read_text())
        self.assertEqual(list(self.home.iterdir()), [self.home / "connections.json"])


class MacBuild(unittest.TestCase):
    def test_explicit_release_signing_and_default_adhoc(self):
        def fake(*argv):
            if argv[0].endswith("/clang"):
                Path(argv[argv.index("-o") + 1]).touch()

        with tempfile.TemporaryDirectory() as tmp, patch.object(credentials, "_run", side_effect=fake) as run:
            dest = Path(tmp) / "Tenon Credentials"
            credentials.build(dest)
            sign = run.call_args.args
            self.assertEqual(sign[sign.index("--sign") + 1], "-")
            self.assertIn("--timestamp=none", sign)
            run.reset_mock()
            fingerprint = "a" * 40
            credentials.build(dest, identity=fingerprint)
            self.assertIn(fingerprint, run.call_args_list[-2].args)
            self.assertIn("anchor apple generic", run.call_args.args[-2])
            with self.assertRaises(ValueError):
                credentials.build(dest, identity="--invalid")


@unittest.skipUnless(
    sys.platform in ("linux", "win32") and os.getenv("TENON_TEST_VAULT") == "1",
    "set TENON_TEST_VAULT=1 for a native credential roundtrip on Windows or Linux",
)
class SystemVault(VaultCase):
    test_four_workers_replace_and_revoke = VaultCase.roundtrip


if __name__ == "__main__":
    result = unittest.main(exit=False).result
    if not result.wasSuccessful():
        sys.exit(1)
    if any(reason == CredentialError.WINDOWS_SESSION for _, reason in result.skipped):
        sys.exit(3)  # The Windows kit must not report an untested vault as passing.
