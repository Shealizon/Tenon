"""Validate the exact GitHub release files. No builds, installs or PyPI credentials here."""

import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.request
import zipfile
from email.parser import BytesParser
from pathlib import Path


REPOSITORY = "Shealizon/Tenon"
PROJECT = "tenon-lean"
TAG = re.compile(r"v(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def filenames(project, version):
    stem = f"{project.replace('-', '_')}-{version}"
    return f"{stem}-py3-none-any.whl", f"{stem}.tar.gz"


def pypi(project, version):
    url = f"https://pypi.org/pypi/{project}/{version}/json"
    try:
        with urllib.request.urlopen(url, timeout=20) as response:
            data = json.load(response)
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            return {}
        raise
    info = data["info"]
    require(info["name"] == project and info["version"] == version, "Wrong PyPI release")
    require(not any(f["yanked"] for f in data["urls"]), "Refusing a yanked release")
    return {f["filename"]: f["digests"]["sha256"] for f in data["urls"]}


def missing(expected, published):
    for name, digest in published.items():
        require(expected.get(name) == digest, f"Unexpected PyPI file or digest: {name}")
    return sorted(expected.keys() - published.keys())


def wait_for(project, version, expected, attempts):
    for attempt in range(attempts):
        if not missing(expected, pypi(project, version)):
            return
        if attempt + 1 < attempts:
            print(f"Waiting for {project} {version} on PyPI...", flush=True)
            time.sleep(15)
    raise ValueError(f"Missing {project} {version} on PyPI")


def check_metadata(raw, version):
    headers = BytesParser().parsebytes(raw, headersonly=True)
    require(headers.get_all("Name") == [PROJECT], "Wrong distribution name")
    require(headers.get_all("Version") == [version], "Wrong distribution version")


def check_archives(directory, version):
    wheel, source = filenames(PROJECT, version)
    stem = source.removesuffix(".tar.gz")
    with zipfile.ZipFile(directory / wheel) as whl, tarfile.open(directory / source, "r:gz") as sdist:
        metadata = f"{stem}.dist-info/METADATA"
        pkg_info = f"{stem}/PKG-INFO"
        require([p for p in whl.namelist() if p.endswith(".dist-info/METADATA")] == [metadata],
                "Unexpected wheel metadata")
        require(sdist.getnames().count(pkg_info) == 1 and sdist.getmember(pkg_info).isfile(),
                "Unexpected source metadata")
        check_metadata(whl.read(metadata), version)
        check_metadata(sdist.extractfile(pkg_info).read(), version)


def validate_release(release, tag, event=None):
    require(TAG.fullmatch(tag), "A stable tag such as v1.2.3 is required")
    require(release["tag_name"] == tag and release["published_at"], "Not the requested release")
    require(release["draft"] is False and release["prerelease"] is False, "Not a final release")
    if event is not None:
        require(event["id"] == release["id"] and event["tag_name"] == tag, "Release changed")
        require(event["draft"] is False and event["prerelease"] is False, "Invalid release event")


def check_files(directory, version, assets):
    names = filenames(PROJECT, version)
    for name in (*names, "SHA256SUMS"):
        matches = [item for item in assets if item["name"] == name]
        require(len(matches) == 1 and matches[0]["state"] == "uploaded", f"Missing asset: {name}")
        require(matches[0]["digest"] == "sha256:" + sha256(directory / name),
                f"GitHub hash mismatch: {name}")
    lines = (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    hashes = {name: sha256(directory / name) for name in names}
    for name, digest in hashes.items():
        entries = [line.split() for line in lines if line.endswith(" " + name)]
        require(entries == [[digest, name]], f"Invalid SHA256SUMS entry: {name}")
    return hashes


def github(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPOSITORY}/{path}"]))


def prepare():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    live = os.environ["GITHUB_EVENT_NAME"] == "release"
    if live:
        require(event["action"] in ("published", "released"), "Unexpected event")
        tag = event["release"]["tag_name"]
        require(os.environ["GITHUB_REF"] == f"refs/tags/{tag}", "Wrong release ref")
    else:
        require(os.environ["GITHUB_EVENT_NAME"] == "workflow_dispatch", "Unexpected event")
        tag = event.get("inputs", {}).get("tag") or github("releases/latest")["tag_name"]
    require(TAG.fullmatch(tag), "Use a final release tag in vX.Y.Z format")
    version = tag[1:]
    release = github(f"releases/tags/{tag}")
    validate_release(release, tag, event["release"] if live else None)
    if live:
        require(github(f"commits/{tag}")["sha"] == os.environ["GITHUB_SHA"], "Tag moved")
    files = Path("release-input")
    files.mkdir()
    args = ["gh", "release", "download", tag, "--repo", REPOSITORY, "--dir", str(files)]
    for name in (*filenames(PROJECT, version), "SHA256SUMS"):
        args.extend(["--pattern", name])
    subprocess.run(args, check=True)
    expected = check_files(files, version, release["assets"])
    if live:
        # Detect replacement after publication, including an edited checksum file.
        for asset in event["release"].get("assets", []):
            if asset["name"] in (*expected, "SHA256SUMS") and asset.get("digest"):
                require(asset["digest"] == "sha256:" + sha256(files / asset["name"]),
                        "Distribution changed since publication")
    check_archives(files, version)
    pending = missing(expected, pypi(PROJECT, version))
    # A manual run exercises the artifact handoff but cannot enter the publishing job.
    selected = pending if live else sorted(expected)
    if selected:
        dist = Path("dist")
        dist.mkdir()
        for name in selected:
            (files / name).rename(dist / name)
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
        print("version=" + version, file=out)
        print("hashes=" + json.dumps(expected, sort_keys=True), file=out)
        print("upload=" + ("true" if live and pending else "false"), file=out)
    print(f"Validated {PROJECT} {version}. Missing on PyPI: {pending}. Release event: {live}.")


def verify():
    version = os.environ["VERSION"]
    require(TAG.fullmatch("v" + version), "Invalid version")
    expected = json.loads(os.environ["HASHES"])
    require(set(expected) == set(filenames(PROJECT, version)), "Invalid file list")
    if os.environ["GITHUB_EVENT_NAME"] == "workflow_dispatch":
        require({f.name: sha256(f) for f in Path("dist").iterdir()} == expected,
                "Artifact handoff failed")
    wait_for(PROJECT, version, expected, attempts=12)
    print(f"PyPI matches the release: {PROJECT} {version}, wheel and source.")


if __name__ == "__main__":
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY, "Wrong repository")
    {"prepare": prepare, "verify": verify}[sys.argv[1]]()
