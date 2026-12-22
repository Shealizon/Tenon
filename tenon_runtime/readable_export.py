"""Readable Lean archives. The checked workspace and preset snapshot are never edited."""

from io import BytesIO
import json
from pathlib import Path
import re
from types import SimpleNamespace
from zipfile import ZIP_DEFLATED, ZipFile

from . import presets
from .background import lease
from .declarations import _DECL, _masked, file_key, module_name, rename_imports
from .monitor_library import _bytes, _digest, _safe_name, _visible
from .proof import LAKE_FILES
from .state import RunError

_GENERATED = re.compile(r"(?:Block[0-9a-f]{16}(?:Refutation)?|TenonCore[0-9a-f]{24})")
_RESERVED = re.compile(r"(?:con|prn|aux|nul|com\d|lpt\d)", re.I)


def _title(decl):
    name = decl.rsplit(".", 1)[-1].replace("'", "_prime")
    title = "".join(w[:1].upper() + w[1:] for w in name.split("_") if w)
    if not title or title[0].isdigit() or _RESERVED.fullmatch(title):
        title = "Lemma" + title
    return title.encode()[:160].decode(errors="ignore")


def _rename(files, entry):
    """Only rename generated modules. A conditional helper takes its caller's name."""
    occupied = {file_key(p) for p in files}
    if len(occupied) != len(files) or any(not _safe_name(p) for p in files):
        raise RunError("工程路径冲突或无效")
    stems, callers = {}, {}
    for name, text in sorted(files.items()):
        path = Path(name)
        if path.name in LAKE_FILES or not _GENERATED.fullmatch(path.stem) or path.suffix != ".lean":
            continue
        code = _masked(text)
        match = _DECL.search(code)
        if not match:
            raise RunError("未识别模块中的声明，请导出原始工程")
        decl = match["name"]
        stems[name] = decl
        if not presets._CORE.fullmatch(decl):
            for core in presets._CALL.findall(code):
                callers.setdefault(core, decl)

    paths, modules = {}, {}
    for name, decl in stems.items():
        path = Path(name)
        title = _title(callers[decl]) + "Proof" if decl in callers else _title(decl)
        if presets._CORE.fullmatch(decl) and decl not in callers:
            title = "ConditionalProof"
        dest = path.with_name(title + ".lean").as_posix()
        if file_key(dest) in occupied:
            suffix = _digest(name.encode())[:8]
            dest = path.with_name(f"{title}_{suffix}.lean").as_posix()
        if file_key(dest) in occupied:
            raise RunError("模块重名，请导出原始工程")
        occupied.add(file_key(dest))
        paths[name] = dest
        modules[module_name(path.relative_to(entry))] = module_name(Path(dest).relative_to(entry))
    if not paths:
        return files, paths
    result = {}
    for name, text in files.items():
        path = Path(name)
        if path.name in LAKE_FILES:
            # Never guess how to edit a Lake configuration or executable script.
            if any(Path(p).stem in text for p in paths):
                raise RunError("Lake 配置引用了原模块名，请导出原始工程")
        elif path.suffix == ".lean":
            text = rename_imports(text, modules)
        result[paths.get(name, name)] = text
    return result, paths


def _binder_origin(row, origins):
    """Lean hygienic binder names embed the source module. Restore only that marker
    before matching the exact audited header. Never rewrite constants or expressions."""
    old = origins.get(row["module"])
    if not old or "_hyg" not in row["type"]:
        return
    levels, tokens = json.loads(row["type"])
    marker = "«_@»." + row["module"] + " "
    for i, token in enumerate(tokens):
        if token.startswith(("forall ", "lam ", "let ")) and '"_hyg"' in token:
            tokens[i] = token.replace(marker, "«_@»." + old + " ")
    row["type"] = json.dumps([levels, tokens], ensure_ascii=False, separators=(",", ":"))


def _archive(home, record, *, src=None, expected=None):
    entry, files = record["entry"], record["files"]
    if record.get("external") or not record["public"]:
        raise RunError("只可整理经过核验的 Tenon 工程或预设")
    if any(not Path(p).is_relative_to(entry) for p in files):
        raise RunError("工程包含本地工作区依赖，请导出原始工程")
    if any(not _visible(text) or re.search(r"https?://[^\s/]+@", text) for text in files.values()):
        raise RunError("源码或配置中含敏感信息或本机路径，请先检查工程")
    renamed, paths = _rename(files, entry)
    relocated = {
        name: dict(info, path=paths.get(info["path"], info["path"]))
        for name, info in record["public"].items()
    }
    proposal = dict(record, files=renamed, public=relocated)
    with lease(home / ".readable-export.lock") as fd:
        if fd is None:
            raise RunError("已有工程正在导出核验，请稍后再试")

        # Project receipts bind to the original declaration graph. Published presets
        # lack axiom sets, so derive their baseline in a separate clean workspace.
        def verify(item, *, export=None):
            return presets._verify(home, src, item, progress=lambda *_a, **_kw: None, export=export)

        if expected is None and paths:
            expected = verify(record)
        origins = {
            module_name(Path(new).relative_to(entry)): module_name(Path(old).relative_to(entry))
            for old, new in paths.items()
        }
        actual = verify(proposal, export=origins)
        if expected is not None and actual != expected:
            raise RunError("整理后公理或实际引用发生变化，已取消导出")
    archive = BytesIO()
    with ZipFile(archive, "w", ZIP_DEFLATED) as out:
        for path, text in sorted(renamed.items()):
            out.writestr(path, text)
    return archive.getvalue()


def preset(home, item):
    return f"tenon-preset-{item['id']}-v{item['version']}.zip", _archive(home, item)


def project(home, run, entry, sources):
    from .delivery_tools import _records
    from .monitor_report import _manifest

    root = sources[entry + "/lean-toolchain"][0].parent
    records = _records(root, run)
    manifest = _manifest(root)
    raw = _bytes(root / ".tenon/nodes.json")
    if not raw or _digest(raw) != manifest.get(".tenon/nodes.json"):
        raise RunError("核验清单已变化")
    files, public, expected = {}, {}, {}
    for name, (path, stamp) in sources.items():
        data = _bytes(path)
        if not data or _digest(data) != stamp or manifest.get(name.removeprefix(entry + "/")) != stamp:
            raise RunError("交付文件与核验记录不符，请导出原始工程")
        files[name] = data.decode()
    for node in json.loads(raw):
        if node["kind"] == "blueprint" or node["status"] == "abandoned":
            continue
        rec = records.get(node["id"])
        if not rec or not rec["passed"] or not node.get("header_hash") or rec.get("direct_refs") is None:
            raise RunError("缺少当前版本的完整核验记录，请导出原始工程")
        name = rec["decl"]
        public[name] = dict(
            path=entry + "/" + node["lean_file"], kind=node["kind"], header=node["header_hash"]
        )
        expected[name] = (sorted(rec["axioms"]), sorted(records[r]["decl"] for r in rec["direct_refs"]))
    src = SimpleNamespace(entry=entry, roots={entry: root})
    record = dict(entry=entry, files=files, public=public, blocks=[])
    return f"tenon-{run}-readable.zip", _archive(home, record, src=src, expected=expected)
