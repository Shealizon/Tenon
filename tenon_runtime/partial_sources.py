"""Conservative external input capture for automatic idle checks, never a proof cache."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys
from time import monotonic

from tenon.kernel_gate import fingerprint
from .proof import elan_toolchain


def _regular(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError("unknown file")
    return path


def _resolve(root, env):
    """Only known local Lake layouts. Never run a locator, shim or package manager."""
    from .protocol import BASIC_LAKEFILE, DEFAULT_TOOLCHAIN, MATHLIB_REVISION, MATHLIB_URL

    spec = _regular(root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if spec != DEFAULT_TOOLCHAIN or (root / "lakefile.lean").exists():
        raise ValueError("unknown toolchain or project configuration")
    if any(k.startswith(("LEAN_", "DYLD_", "LD_", "LAKE_")) or k == "ELAN_TOOLCHAIN" for k in env):
        raise ValueError("ambient toolchain override")
    config = _regular(root / "lakefile.toml").read_text(encoding="utf-8")
    lock = json.loads(_regular(root / "lake-manifest.json").read_bytes())
    if (
        lock.get("lakeDir", ".lake") != ".lake"
        or lock.get("packagesDir", ".lake/packages") != ".lake/packages"
    ):
        raise ValueError("nonstandard package root")
    packages = lock["packages"]
    if not isinstance(packages, list):
        raise ValueError("unknown package set")
    expected = BASIC_LAKEFILE
    if packages:
        requirement = f'[[require]]\nname = "mathlib"\ngit = "{MATHLIB_URL}"\nrev = "{MATHLIB_REVISION}"\n\n'
        expected = expected.replace("[[lean_lib]]", requirement + "[[lean_lib]]")

        def pins(items):
            rows = [
                (p["name"], p["url"], p["rev"])
                for p in items
                if p["type"] == "git"
                and not p.get("subDir")
                and re.fullmatch(r"[\w-]+", p["name"])
                and re.fullmatch(r"[0-9a-f]{40}", p["rev"])
                and p.get("configFile") in ("lakefile.lean", "lakefile.toml")
                and p.get("manifestFile") in (None, "lake-manifest.json")
            ]
            if len(set(n for n, _, _ in rows)) != len(items):
                raise ValueError("unknown dependency")
            return set(rows)

        cache = root / ".lake/packages"
        lib = cache / "mathlib"
        for p in packages:
            if not re.fullmatch(r"[\w-]+", p["name"]):
                raise ValueError("unknown name")
            folder = cache / p["name"]
            if folder.resolve(strict=True) != folder:
                raise ValueError("mounted dependency")
        _regular(lib / ".lake/build/lib/lean/Mathlib.olean")
        inherited = json.loads(_regular(lib / "lake-manifest.json").read_bytes())["packages"]
        if pins(packages) != pins(inherited) | {("mathlib", MATHLIB_URL, MATHLIB_REVISION)}:
            raise ValueError("unrecognized manifest")
    if config != expected:
        raise ValueError("nonstandard Lake inputs")
    if any(not Path(d).is_absolute() for d in env["PATH"].split(os.pathsep)):
        raise ValueError("relative executable search path")
    installed = [Path(shutil.which(n, path=env["PATH"]) or "").resolve(strict=True) for n in ("lean", "lake")]
    home = elan_toolchain(spec)
    # Elan proxies are hardlinks. Bind both the proxy and its configured local target.
    proxy = shutil.which("elan", path=env["PATH"])
    extra = []
    if proxy and all(p.samefile(proxy) for p in installed):
        import tomllib

        settings = _regular(home.parent.parent / "settings.toml")
        if tomllib.loads(settings.read_text(encoding="utf-8")).get("overrides"):
            raise ValueError("directory-specific override")
        extra = [settings, *installed]
        prefix = home.resolve(strict=True)
    else:
        prefix = installed[0].parent.parent
        if installed != [prefix / "bin" / n for n in ("lean", "lake")]:
            raise ValueError("mixed executable roots")
    for name in ("lean", "lake"):
        tool = _regular(prefix / "bin" / name)
        if not os.access(tool, os.X_OK):
            raise ValueError("unavailable executable")
    _regular(prefix / "lib/lean/Init.olean")
    return [root / ".lake", prefix / "bin", prefix / "lib"], extra


def _version(s):
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns, s.st_mode)


def inventory(roots, extra, *, content, cancel=None):
    """Include private objects and traces, not just Git state or .hash sidecars.

    Use a metadata pass before the audit, then check for concurrent changes and
    bind the actual bytes. A changed timestamp can only cause an extra audit.
    """
    meta = hashlib.sha256()
    data = hashlib.sha256()
    next_check = monotonic()

    def check():
        nonlocal next_check
        if cancel and monotonic() >= next_check:
            if cancel():
                raise ValueError("cancelled")
            next_check = monotonic() + 0.25

    def add(path, info):
        check()
        if not stat.S_ISREG(info.st_mode):
            raise ValueError("special file")
        key = _version(info)
        meta.update(os.fsencode(path) + b"\0" + str(key).encode() + b"\0")
        if content:
            h = hashlib.sha256()
            with open(path, "rb") as f:
                if key != _version(os.fstat(f.fileno())):
                    raise ValueError("file changed")
                while chunk := f.read(1024**2):
                    h.update(chunk)
                    if len(chunk) == 1024**2:
                        check()
                if key != _version(os.fstat(f.fileno())):
                    raise ValueError("file changed")
            data.update(h.digest())

    def walk(root, boundary):
        start = os.stat(root, follow_symlinks=False)
        if not stat.S_ISDIR(start.st_mode):
            raise ValueError("redirected directory")
        meta.update(os.fsencode(root) + b"\0")
        with os.scandir(root) as entries:
            children = sorted(entries, key=lambda f: f.name)
        for f in children:
            info = f.stat(follow_symlinks=False)
            if stat.S_ISDIR(info.st_mode):
                if f.name != ".git":
                    walk(f.path, boundary)
            elif stat.S_ISLNK(info.st_mode):
                # Only internal regular-file aliases, e.g. a dylib version link.
                target = Path(f.path).resolve(strict=True)
                if not target.is_relative_to(boundary) or not target.is_file():
                    raise ValueError("unknown linked input")
                meta.update(os.fsencode(f.path) + b"\0" + os.fsencode(target) + b"\0")
                add(target, target.stat())
            else:
                add(f.path, info)
        if _version(start) != _version(os.stat(root, follow_symlinks=False)):
            raise ValueError("unstable directory")

    for root in roots:
        if root.resolve(strict=True) != root:
            raise ValueError("redirected root")
        walk(root, root)
    for path in extra:
        add(_regular(path), path.lstat())
    return meta.hexdigest(), data.hexdigest() if content else None


def external(project, root, *, content):
    if sys.platform not in ("darwin", "linux"):
        raise ValueError("no stable change-time check")
    env = project._child_environment()
    roots, extra = _resolve(root, env)
    # Bind the actual Python interpreter and complete runtime/kernel sources.
    runtime = Path(__file__).resolve().parent
    extra = [*extra, Path(sys.executable).resolve(strict=True), *sorted(runtime.glob("*.py"))]
    versions, contents = inventory(roots, extra, content=content, cancel=project.cancel)
    return fingerprint([versions, env, str(runtime), sys.version]), contents
