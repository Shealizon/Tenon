"""Convert one local PDF or one explicitly requested arXiv source into a text attachment."""

from contextlib import contextmanager
import gzip
from http.client import HTTPException
from io import BytesIO
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from urllib.request import HTTPRedirectHandler, Request, build_opener
import zlib

from .state import RunError
from .version import USER_AGENT


PDF_LIMIT = 32 << 20
_TEXT_LIMIT = 10 << 20
_PAGES = 2000
_SLOTS = threading.BoundedSemaphore(2)
_ARXIV = r"(?:\d{2}(?:0[1-9]|1[012])\.\d{4,5}|[a-z][a-z.-]{0,26}/\d{7})(?:v[1-9]\d{0,4})?"
_STAMP = re.compile(r"(?im)^\s*arxiv\s*:\s*(" + _ARXIV + r")(?![\w.])", re.ASCII)


@contextmanager
def _slot():
    if not _SLOTS.acquire(blocking=False):
        raise RunError("其他文档正在解析，请稍后重试")
    try:
        yield
    finally:
        _SLOTS.release()


# macOS provides PDFKit. Read only bibliographic fields and the text layer.
# PDF bytes enter on stdin and never become executable arguments or script text.
_PDFKIT = r"""
ObjC.import('Foundation')
ObjC.import('PDFKit')
const doc=$.PDFDocument.alloc.initWithData($.NSFileHandle.fileHandleWithStandardInput.readDataToEndOfFile)
if(!doc || !doc.js) throw Error('invalid')
if(doc.isLocked) throw Error('locked')
if(doc.pageCount>2000) throw Error('tooLarge')
const out=$.NSFileHandle.fileHandleWithStandardOutput
"""
_PDFKIT_INFO = r"""
let info=''
try {
  for(const key of ['Title','Author']) {
    const value=ObjC.unwrap(doc.documentAttributes.objectForKey(key))
    if(typeof value==='string' && value.length<=4096)
      info+=key+': '+value.replace(/[\r\n\f]/g,' ')+'\n'
  }
} catch (_) {}
out.writeData($(info+'\f').dataUsingEncoding($.NSUTF8StringEncoding))
"""
_PDFKIT_TEXT = r"""
for(let i=0; i<doc.pageCount; ++i) {
  const page=ObjC.unwrap(doc.pageAtIndex(i).string)||''
  out.writeData($(page.replace(/\f/g,' ')+'\f').dataUsingEncoding($.NSUTF8StringEncoding))
}
"""
# Avoid preexec_fn inside HTTP threads. Cap the child, including output from
# malformed or very compressed PDFs. Run it outside all project directories.
_GUARD = """
import os,resource,sys
resource.setrlimit(resource.RLIMIT_CPU, (18,18))
resource.setrlimit(resource.RLIMIT_FSIZE, (11<<20,11<<20))
if sys.platform.startswith("linux"):
    resource.setrlimit(resource.RLIMIT_AS, (768<<20,768<<20))
os.execv(sys.argv[1],sys.argv[1:])
"""


def _validate_pdf(payload):
    if not (payload.startswith(b"%PDF-") and b"%%EOF" in payload[-8192:]):
        raise RunError("PDF 文件无效，请检查文件或改用 .tex 原稿")
    if len(payload) > PDF_LIMIT:
        raise RunError("PDF 文件不能超过 32 MiB")


def _extract(payload, command, limit):
    try:
        with tempfile.TemporaryDirectory(prefix="tenon-pdf-") as folder:
            env = dict(HOME=folder, TMPDIR=folder, PATH="/usr/bin:/bin", LC_ALL="C")
            if sys.platform == "win32":
                from tenon._win32 import document_command

                args = document_command(command, env, folder, 18, 11)
            else:
                args = [sys.executable, "-I", "-c", _GUARD, *command]
            with tempfile.TemporaryFile(dir=folder) as out, tempfile.TemporaryFile(dir=folder) as err:
                proc = subprocess.run(
                    args,
                    cwd=folder,
                    env=env,
                    input=payload,
                    stdout=out,
                    stderr=err,
                    timeout=24,
                )
                out.seek(0)
                err.seek(0)
                raw = out.read(limit + 1)
                failure = err.read(4096)
    except subprocess.TimeoutExpired as exc:
        raise RunError("PDF 解析超时，请拆分文档") from exc
    except OSError as exc:
        raise RunError("本机 PDF 解析器不可用，请上传文本原稿") from exc
    if len(raw) > limit or b"tooLarge" in failure:
        raise RunError("PDF 超过 2000 页或文本超过 10 MiB，请拆分文档")
    if proc.returncode:
        if b"locked" in failure or b"password" in failure.lower():
            raise RunError("PDF 已加密，请先解锁")
        raise RunError("无法读取 PDF，请检查文件或改用 .tex 原稿")
    return raw.decode("utf-8", "replace").replace("\0", "")


def _pdf_fields(text):
    fields = {}
    for key, raw in re.findall(r"(?m)^(Title|Author):([^\n\f]*)", text):
        value = " ".join(raw.split())
        if (
            not value.isprintable()
            or "�" in value
            or not any(c.isalpha() for c in value)
            or re.fullmatch(
                r"untitled(?: document)?\d*|unknown|anonymous|未命名|无标题|.*\.(pdf|docx?)", value, re.I
            )
            or re.match(r"^(?:/|[a-z]:[\\/]|file:|Microsoft Word - )", value, re.I)
        ):
            continue
        if key == "Title" and len(value) <= 500:
            fields["title"] = value
        if key == "Author" and len(value) <= 4096:
            names = [x.strip() for x in re.split(r"[;；、]|\s+and\s+", value) if x.strip()]
            if names and len(names) <= 80 and all(len(x) <= 320 for x in names):
                fields["authors"] = names
    return fields


def _pdfkit(script):
    return ["/usr/bin/osascript", "-l", "JavaScript", "-e", _PDFKIT + script]


def pdf_metadata(payload):
    """Read only document properties for an existing PDF. Missing tools are optional."""
    _validate_pdf(payload)
    if sys.platform == "darwin":
        command = _pdfkit(_PDFKIT_INFO)
    elif executable := shutil.which("pdfinfo"):
        command = [str(Path(executable).resolve()), "-enc", "UTF-8", "-"]
    else:
        return {}
    return _pdf_fields(_extract(payload, command, 65536))


def _pages(payload, metadata):
    _validate_pdf(payload)
    if sys.platform == "darwin":
        raw = _extract(payload, _pdfkit(_PDFKIT_INFO + _PDFKIT_TEXT), _TEXT_LIMIT + 65536)
        fields, _, raw = raw.partition("\f")
        metadata.update(_pdf_fields(fields))
    elif executable := shutil.which("pdftotext"):
        command = [str(Path(executable).resolve()), "-enc", "UTF-8", "-eol", "unix", "-", "-"]
        raw = _extract(payload, command, _TEXT_LIMIT)
        try:
            metadata.update(pdf_metadata(payload))
        except RunError:
            pass  # Poppler's optional metadata reader must never block a readable transcript.
    else:
        raise RunError("未找到 pdftotext，请安装 Poppler 或上传文本原稿")
    # osascript appends a newline after its final result. Preserve blank pages
    # so that Pilot's page references agree with the PDF viewer.
    return raw.rstrip("\r\n").removesuffix("\f").split("\f")


def parse_pdf(payload, *, allow_empty=False):
    metadata = {}
    with _slot():
        pages = _pages(payload, metadata)
    if len(pages) > _PAGES:
        raise RunError("PDF 超过 2000 页，请拆分文档")
    if not any(p.strip() for p in pages):
        if allow_empty:
            return dict(content="", pages=len(pages), arxiv=None, pdf_meta=metadata)
        raise RunError("PDF 没有可提取的文字层，暂不支持扫描件 OCR，请改用 TeX 或文本")
    content = "\n\n".join(f"【PDF 第 {i} 页】\n{page.strip()}" for i, page in enumerate(pages, 1))
    if len(content.encode()) > _TEXT_LIMIT:
        raise RunError("解析文本超过 10 MiB，请拆分文档")
    # Detect only first-page stamps, not arbitrary citations elsewhere.
    match = _STAMP.search(pages[0])
    return dict(content=content, pages=len(pages), arxiv=match[1] if match else None, pdf_meta=metadata)


class _NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args):
        raise RunError("arXiv 返回了跳转，已保留 PDF 文本")


def _bounded(response, maximum=PDF_LIMIT, deadline=None):
    deadline = deadline or time.monotonic() + 20
    data = bytearray()
    while len(data) <= maximum:
        block = response.read1(min(65536, maximum + 1 - len(data)))
        if time.monotonic() > deadline:
            raise TimeoutError
        if not block:
            return bytes(data)
        data.extend(block)
    raise RunError("文件超过大小限制")


def _arxiv(path, *, maximum=PDF_LIMIT, api=False):
    host = "export.arxiv.org" if api else "arxiv.org"
    req = Request(
        "https://" + host + "/" + path, headers={"User-Agent": f"{USER_AGENT} (user-requested paper)"}
    )
    with build_opener(_NoRedirect).open(req, timeout=8) as response:
        return _bounded(response, maximum)


def _download(key):
    return _arxiv("src/" + key)


def _tex(raw):
    if raw.startswith(b"\x1f\x8b"):
        with gzip.GzipFile(fileobj=BytesIO(raw)) as src:
            raw = src.read((48 << 20) + 1)
        if len(raw) > 48 << 20:
            raise RunError("arXiv 解压内容过大，已保留 PDF 文本")
    # Some submissions contain one TeX source, others a tar with many files.
    # Never extract paths to disk, follow links, run TeX, or fetch \input files.
    docs = []
    try:
        archive = tarfile.open(fileobj=BytesIO(raw), mode="r:")
    except tarfile.ReadError:
        if len(raw) <= _TEXT_LIMIT and b"\0" not in raw:
            docs.append(("", raw.decode("utf-8-sig")))
    else:
        with archive:
            size = 0
            for i, item in enumerate(archive):
                if i >= 2500:
                    raise RunError("arXiv 包含过多文件，已保留 PDF 文本")
                path = PurePosixPath(item.name)
                if (
                    item.type not in (tarfile.REGTYPE, tarfile.AREGTYPE)
                    or item.sparse
                    or path.suffix.lower() not in (".tex", ".ltx")
                    or path.is_absolute()
                    or ".." in path.parts
                    or not item.name.isprintable()
                    or len(item.name) > 256
                ):
                    continue
                size += item.size
                if item.size < 0 or size > _TEXT_LIMIT:
                    raise RunError("TeX 文本超过 10 MiB，已保留 PDF 文本")
                with archive.extractfile(item) as stream:
                    doc = stream.read(item.size).decode("utf-8-sig")
                if "\0" not in doc:
                    docs.append((str(path), doc))

    def main(pair):
        return bool(
            re.search(r"(?m)^\s*\\(?:documentclass|documentstyle|begin\s*\{document\}|starttext)", pair[1])
        )

    if not any(main(d) for d in docs):
        raise RunError("未找到可用的 TeX 原稿，已保留 PDF 文本")
    docs.sort(key=lambda d: not main(d))
    content = "\n\n".join(("% " + name + "\n" if name else "") + text for name, text in docs)
    if len(content.encode()) > _TEXT_LIMIT:
        raise RunError("TeX 文本超过 10 MiB，已保留 PDF 文本")
    return content


def arxiv_tex(data):
    key = data.get("arxiv")
    if set(data) != {"arxiv"} or not isinstance(key, str) or not re.fullmatch(_ARXIV, key, re.ASCII | re.I):
        raise RunError("arXiv 编号无效")
    with _slot():
        try:
            return dict(content=f"% arXiv:{key}\n" + _tex(_download(key)))
        except (
            OSError,
            ValueError,
            EOFError,
            OverflowError,
            tarfile.TarError,
            HTTPException,
            zlib.error,
        ) as exc:
            raise RunError("未能读取 arXiv 原稿，已保留 PDF 文本") from exc
