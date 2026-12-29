"""Private, disposable, single-commit Git packs for interrupted system installs.

Called only under the install lock. No path, URL or revision is accepted from
a request or from cache metadata. The root commit authenticates the dependency
manifest. Reconstruct a fresh checkout even on the immediate retry.
"""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import tempfile

from tenon.portable import kill_tree, open_local, private, private_dir, relative_path
from .proof import inside, ProofError
from .protocol import MATHLIB_URL

_LIMIT = 256 * 1024 * 1024
_MISS = (OSError, ValueError, KeyError, TypeError, ProofError)


def _require(ok):
    if not ok:
        raise ValueError("invalid dependency pack")


def _regular(path, limit=None):
    info = path.lstat()
    _require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1)
    _require(limit is None or info.st_size <= limit)
    _require(not getattr(info, "st_file_attributes", 0) & 0x400)


def _objects(repo, check):
    # Never invoke Git in the source repository, or allow alternates,
    # promisor files, hooks or the source's Git settings to travel with it.
    objects = inside(repo, "objects")
    for folder in objects.iterdir():
        check()
        _require(re.fullmatch(r"[0-9a-f]{2}|pack|info", folder.name))
        _require(inside(objects, folder.name).is_dir())
        pattern = {
            "pack": r"pack-[0-9a-f]{40}\.(pack|idx|rev|bitmap)",
            "info": r"packs|commit-graph",
        }.get(folder.name, r"[0-9a-f]{38}")
        for file in folder.iterdir():
            check()
            _require(re.fullmatch(pattern, file.name))
            _regular(file)
    return str(objects)


def _git(cwd, check, *args, stdin=None, stdout=None, **options):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(
        GIT_ALLOW_PROTOCOL="",
        GIT_CONFIG_GLOBAL=os.devnull,
        GIT_CONFIG_NOSYSTEM="1",
        GIT_TERMINAL_PROMPT="0",
        GIT_NO_LAZY_FETCH="1",
        **options,
    )
    check()
    with subprocess.Popen(
        ["git", *args],
        cwd=cwd,
        env=env,
        start_new_session=True,
        creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        stdin=stdin or subprocess.DEVNULL,
        stdout=stdout or subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    ) as child:
        try:
            while child.poll() is None:
                check()
                if stdout is not None:
                    _require(os.fstat(stdout.fileno()).st_size <= _LIMIT)
                try:
                    child.wait(timeout=0.2)
                except subprocess.TimeoutExpired:
                    continue
        except BaseException:
            try:
                kill_tree(child)
            except ProcessLookupError:
                pass
            raise
        _require(child.returncode == 0)


def _pack(source, repo, url, rev, check, stream):
    git = inside(source, ".git")
    for name in ("HEAD", "config"):
        _regular(inside(git, name), 65536)
    _require((git / "HEAD").read_bytes().strip() == rev.encode())
    with tempfile.TemporaryFile(dir=repo.parent) as origin:
        _git(
            repo,
            check,
            "config",
            "--no-includes",
            "--file",
            str(git / "config"),
            "--get-all",
            "remote.origin.url",
            stdout=origin,
        )
        origin.seek(0)
        _require(origin.read().splitlines() == [url.encode()])
    with (repo / ".git/shallow").open("rb") as head:
        _git(
            repo,
            check,
            "-c",
            "core.commitGraph=false",
            "pack-objects",
            "--stdout",
            "--revs",
            "--threads=1",
            stdin=head,
            stdout=stream,
            GIT_OBJECT_DIRECTORY=_objects(git, check),
        )
    stream.seek(0)


def _pins(repo, toolchain):
    _require((repo / "lean-toolchain").read_text(encoding="utf-8").strip() == toolchain)
    lock = json.loads((repo / "lake-manifest.json").read_bytes())
    _require(
        isinstance(lock, dict) and isinstance(lock.get("packages"), list) and len(lock["packages"]) <= 32
    )
    names = {"mathlib"}
    pins = []
    for p in lock["packages"]:
        name, url, rev = p["name"], p["url"], p["rev"]
        _require(p["type"] == "git" and re.fullmatch(r"[A-Za-z0-9_-]{1,64}", name))
        _require(relative_path(name) and name.lower() not in names and re.fullmatch("[0-9a-f]{40}", rev))
        _require(re.fullmatch(r"https://github\.com/[\w-]+/[\w-][\w.-]*(?:\.git)?", url, re.ASCII))
        names.add(name.lower())
        pins.append((name, url, rev))
    return pins


def _unpack(repo, stream, url, rev, check):
    _require(0 < os.fstat(stream.fileno()).st_size <= _LIMIT)
    with tempfile.TemporaryFile(dir=repo.parent) as listing:
        _git(
            repo,
            check,
            "index-pack",
            "--threads=1",
            "--stdin",
            f"--max-input-size={_LIMIT}",
            stdin=stream,
            stdout=listing,
        )
        # index-pack passes through unread bytes. Never accept an appended payload.
        listing.seek(0)
        _require(re.fullmatch(rb"pack\t[0-9a-f]{40}\r?\n", listing.read(64)))
        listing.seek(0)
        listing.truncate()
        _git(repo, check, "fsck", "--full", "--unreachable", "--no-reflogs", rev, stdout=listing)
        _require(listing.tell() == 0)
        _git(repo, check, "ls-tree", "-rl", rev, stdout=listing)
        listing.seek(0)
        total = 0
        for line in listing:
            _require(line.startswith((b"100644 blob ", b"100755 blob ")))
            total += int(line.split(b"\t", 1)[0].split()[-1])
            _require(total <= 4 * _LIMIT)
    _git(repo, check, "checkout", "-q", "--detach", rev)
    _git(repo, check, "remote", "add", "origin", url)


def reuse(main, toolchain, revision, check, *, save=False, known=None):
    """Save verified downloads after transport failure, or seed only fresh checkouts."""
    expected, used = {}, []
    try:
        cache = inside(main.parent.parent, ".resume")
        if save:
            private_dir(cache)
        if not cache.is_dir() or not private(cache):
            return expected, used
    except _MISS:
        return expected, used

    # A second interruption can add newly completed dependencies, using
    # the pins verified when this very attempt was seeded.
    pins = [(n, *v) for n, v in known.items()] if save and known else [("mathlib", MATHLIB_URL, revision)]
    for name, url, rev in pins:
        check()
        key = sha256(json.dumps([toolchain, revision, name, url, rev]).encode()).hexdigest()
        path = cache / key
        try:
            target = inside(main, f".lake/packages/{name}")
            if save:
                if path.exists() or path.is_symlink() or not target.is_dir():
                    continue
            else:
                _regular(path, _LIMIT)
            with tempfile.TemporaryDirectory(dir=main.parent) as tmp:
                temp = Path(tmp)
                repo = temp / "p"
                repo.mkdir()
                _git(repo, check, "init", "-q", "--template=")
                (repo / ".git/shallow").write_bytes(rev.encode() + b"\n")
                pack = temp / "pack" if save else path
                flags = os.O_RDWR | os.O_CREAT | os.O_EXCL if save else os.O_RDONLY
                with os.fdopen(open_local(pack, flags), "r+b" if save else "rb") as stream:
                    _require(private(stream.fileno()))
                    if save:
                        _pack(target, repo, url, rev, check, stream)
                    _unpack(repo, stream, url, rev, check)
                if name == "mathlib":
                    deps = _pins(repo, toolchain)
                check()
                if save:
                    pack.rename(path)
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    repo.rename(target)
                    used.append(path)
                if name == "mathlib" and not known:
                    pins.extend(deps)
                    expected = {n: (u, r) for n, u, r in pins}
        except _MISS:
            # A miss can only cost another normal download.
            continue
    return expected, used
