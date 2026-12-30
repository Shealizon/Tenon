"""Public paper lookup, pinned arXiv versions and local, content-addressed originals.

Network input is data only. Downloads never choose a local path, execute TeX, or
gain permission to operate on a project. Pilot checks thread access before read().
"""

from hashlib import sha256
import gzip
from html.parser import HTMLParser
from http.client import HTTPSConnection, HTTPException
from io import BytesIO
import ipaddress
import os
from pathlib import Path
import re
import socket
import ssl
import stat
import tarfile
import threading
import time
from urllib.parse import urlencode, urljoin, urlsplit
from xml.etree import ElementTree as ET
import zlib

from tenon.portable import file_change_token, open_local, owned, private_dir, write_private
from . import documents as docs
from .pilot_web import _url, validate
from .state import RunError
from .version import USER_AGENT


_ID = re.compile(
    r"(?:(?:https?://(?:www\.|export\.)?arxiv\.org/(?:abs|pdf|src|html)/)|arxiv:\s*)?"
    r"(" + docs._ARXIV + r")(?:\.pdf)?(?:[?#].*)?",
    re.I | re.ASCII,
)
SEARCH_LIMIT = 10
_META_LIMIT = 1024 * 1024
_ERRORS = (
    OSError,
    ValueError,
    EOFError,
    OverflowError,
    HTTPException,
    ET.ParseError,
    tarfile.TarError,
    zlib.error,
)
_api_lock = threading.Lock()
_next_call = 0.0


def identifier(value):
    match = _ID.fullmatch(value.strip()) if isinstance(value, str) else None
    return match[1] if match else None


def _entry(key, title, authors, summary):
    return dict(
        arxiv=key,
        title=" ".join(title.split())[:350],
        authors=list(authors)[:16],
        summary=" ".join(summary.split())[:1200],
        url="https://arxiv.org/abs/" + key,
    )


class _Citation(HTMLParser):
    """The abstract page identifies this submission in its version history."""

    def __init__(self):
        super().__init__()
        self.authors, self.fields = [], {}

    def handle_starttag(self, tag, attrs):
        if tag == "meta":
            fields = dict(attrs)
            key, value = fields.get("name"), fields.get("content") or ""
            if key == "citation_author":
                self.authors.append(value[:140])
            elif key in ("citation_title", "citation_arxiv_id", "citation_abstract"):
                self.fields[key] = value


def _metadata(key):
    page = docs._arxiv("abs/" + key, maximum=_META_LIMIT).decode()
    metadata = _Citation()
    metadata.feed(page)
    fields = metadata.fields
    # On a versioned /abs page, only the selected version is in <strong>.
    revision = re.search(r"<strong>\s*\[(v[1-9][0-9]{0,4})\]\s*</strong>", page)
    base = re.sub("v[0-9]+$", "", key)
    if not fields.get("citation_title") or fields.get("citation_arxiv_id") != base or not revision:
        raise RunError("未能核对 arXiv 编号与版本")
    version = base + revision[1]
    if key not in (base, version):
        raise RunError("该版本与请求不符，请核对论文编号")
    return _entry(version, fields["citation_title"], metadata.authors, fields.get("citation_abstract", ""))


def _query(expression, *, recent=False):
    # The legacy arXiv API permits one connection and one request every three seconds.
    global _next_call
    params = urlencode(dict(search_query=expression, max_results=SEARCH_LIMIT))
    if recent:
        params += "&sortBy=submittedDate&sortOrder=descending"
    with _api_lock:
        time.sleep(max(0, _next_call - time.monotonic()))
        _next_call = time.monotonic() + 3
        raw = docs._arxiv("api/query?" + params, maximum=_META_LIMIT, api=True)
    text = raw.decode("utf-8")
    if "<!DOCTYPE" in text or "<!ENTITY" in text:
        raise RunError("论文索引格式无效")
    entries, seen = [], set()
    for entry in ET.fromstring(text).findall("{*}entry"):
        key = identifier(entry.findtext("{*}id", ""))
        title = entry.findtext("{*}title", "")
        if not key or not title.strip() or key.casefold() in seen:
            continue
        seen.add(key.casefold())
        authors = [(item.text or "")[:140] for item in entry.findall("{*}author/{*}name")]
        entries.append(_entry(key, title, authors, entry.findtext("{*}summary", "")))
        if recent:
            entries[-1]["published"] = entry.findtext("{*}published", "")[:10]
        if len(entries) == SEARCH_LIMIT:
            break
    return entries


def search(query):
    try:
        validate(query)
        key = identifier(query)
        if key:
            results = [_metadata(key)]
        else:
            phrase = query.strip().replace('"', "")
            results = _query('all:"' + phrase + '"')
            # A title fragment followed by an author's surname is not an exact phrase.
            # Relax ordering once, preserving all meaningful terms and the API rate cap.
            if not results:
                words = dict.fromkeys(
                    w
                    for w in re.findall(r"\w+", phrase)
                    if len(w) >= 2 and w.lower() not in ("of", "a", "an", "the", "or", "and", "on", "in")
                )
                if 2 <= len(words) <= 12:
                    results = _query(" AND ".join('all:"' + w + '"' for w in words))
        if results:
            return dict(results=results)
        message = "未找到匹配论文，可改用英文题名、编号或网页搜索"
    except RunError as exc:
        message = str(exc)
    except _ERRORS:
        message = "论文索引暂不可用，可改用网页搜索或直接提供论文编号"
    return dict(results=[], error=message)


class _PublicHTTPS(HTTPSConnection):
    """Resolve only once, connect to a checked IP and still verify TLS using the original host."""

    def connect(self):
        addresses = socket.getaddrinfo(self.host, 443, type=socket.SOCK_STREAM)
        for _, _, _, _, dest in addresses:
            ip = ipaddress.ip_address(dest[0])
            if (
                not ip.is_global
                or ip.is_multicast
                or ip.is_reserved
                or getattr(ip, "ipv4_mapped", None)
                or getattr(ip, "sixtofour", None)
            ):
                raise RunError("仅支持公开 HTTPS 论文地址")
        if not addresses:
            raise RunError("论文网站暂不可用")
        family, kind, proto, _, dest = addresses[0]
        with socket.socket(family, kind, proto) as sock:
            sock.settimeout(self.timeout)
            sock.connect(dest)
            self.sock = ssl.create_default_context().wrap_socket(sock, server_hostname=self.host)


def _public_pdf(url):
    deadline = time.monotonic() + 20
    for _ in range(3):
        target = _url(url)
        if not target or not target.isascii():
            raise RunError("请提供公开 HTTPS 论文地址")
        parsed = urlsplit(target)
        left = deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError
        conn = _PublicHTTPS(parsed.hostname, timeout=min(8, left))
        try:
            path = parsed._replace(netloc="", scheme="").geturl()
            conn.request("GET", path, headers={"User-Agent": USER_AGENT, "Accept": "application/pdf"})
            with conn.getresponse() as response:
                if response.status in (301, 302, 303, 307, 308) and response.getheader("Location"):
                    url = urljoin(target, response.getheader("Location"))
                    continue
                if response.status != 200:
                    raise RunError("无法取得论文，请提供公开 PDF 直链或上传文件")
                if response.length is not None and response.length > docs.PDF_LIMIT:
                    raise RunError("PDF 文件不能超过 32 MiB")
                return docs._bounded(response, deadline=deadline)
        finally:
            conn.close()
    raise RunError("论文链接跳转次数过多")


def _storage(home):
    folder = Path(home) / "pilot" / "papers"
    for parent in (folder.parent, folder):
        private_dir(parent)
        if parent.is_symlink() or not owned(parent):
            raise RunError("原件目录不可用")
    return folder


def _save(home, raw, name, content, url, **details):
    digest = sha256(raw).hexdigest()
    folder = _storage(home)
    write_private(folder / digest, raw)
    return dict(id=digest, name=name, content=content, url=url, **details)


def _verified(stream, key):
    raw = stream.read(docs.PDF_LIMIT + 1)
    if len(raw) > docs.PDF_LIMIT or sha256(raw).hexdigest() != key:
        raise RunError("原件已变化，请重新获取")
    return raw


# One recent fingerprint, never file contents. Concurrent readers of different
# papers can only cause an extra full verification.
_last_pdf = None


def _pdf_part(stream, key, info, header):
    global _last_pdf

    def stamp(s):
        return key, s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns

    size = info.st_size
    part = re.fullmatch(r"bytes=([0-9]{1,10})-([0-9]{1,10})", header)
    if not part or not (int(part[1]) < size and int(part[1]) <= int(part[2])):
        return b"", f"bytes */{size}"
    start, end = int(part[1]), min(size - 1, int(part[2]))
    whole = not start and size <= 640 * 1024
    if whole:
        end = size - 1
    # The first segment verifies the whole PDF. Reuse that result only for
    # follow-ups against an unchanged, freshly opened and authorized descriptor.
    fd = stream.fileno()
    change = file_change_token(fd, info)
    fingerprint = stamp(info), change
    content_range = f"bytes {start}-{end}/{size}"
    if start and change is not None and fingerprint == _last_pdf:
        stream.seek(start)
        body = stream.read(end - start + 1)
        after = os.fstat(fd)
        if len(body) == end - start + 1 and (stamp(after), file_change_token(fd, after)) == fingerprint:
            return body, content_range
        # A missing or changed stamp cannot authorize even an unchanged slice.
        stream.seek(0)
    raw = _verified(stream, key)
    if not raw.startswith(b"%PDF-"):
        raise RunError("原件不是 PDF")
    after = os.fstat(fd)
    current = file_change_token(fd, after)
    if (
        len(raw) != size
        or stamp(after) != stamp(info)
        or (change is not None and current is not None and change != current)
    ):
        raise RunError("原件已变化，请重新获取")
    if whole:
        return raw, None
    _last_pdf = fingerprint if change is not None and current == change else None
    return raw[start : end + 1], content_range


def read(home, key, name=None, *, byte_range=None):
    if not isinstance(key, str) or not re.fullmatch("[0-9a-f]{64}", key):
        raise RunError("原件编号无效")
    try:
        file = _storage(home) / key
        with os.fdopen(open_local(file, os.O_RDONLY), "rb") as stream:
            info = os.fstat(stream.fileno())
            if not stat.S_ISREG(info.st_mode) or not owned(stream.fileno(), info) or info.st_nlink != 1:
                raise RunError("原件不可用")
            if byte_range is not None:
                raw, content_range = _pdf_part(stream, key, info, byte_range)
            else:
                raw = _verified(stream, key)
    except OSError as exc:
        raise RunError("原件不存在或不可读") from exc
    # Only server-derived ASCII stems can enter the download header. Never
    # use the remote filename, URL query string or content disposition.
    match = re.fullmatch(r"([A-Za-z0-9_-][A-Za-z0-9._-]{0,110})\.(pdf\.txt|tex)", name or "")
    stem = match[1] if match else ""
    if byte_range is not None:
        return raw, "application/pdf", (stem or "paper") + ".pdf", content_range
    if raw.startswith(b"%PDF-"):
        return raw, "application/pdf", (stem or "paper") + ".pdf"
    stem = stem or "source"
    if raw.startswith(b"\x1f\x8b"):
        with gzip.GzipFile(fileobj=BytesIO(raw)) as source:
            packed = source.read(262)[257:] == b"ustar"
        return raw, "application/gzip", stem + (".tar.gz" if packed else ".tex.gz")
    if raw[257:262] == b"ustar":
        return raw, "application/x-tar", stem + ".tar"
    return raw, "text/plain; charset=utf-8", stem + ".tex"


def _tex(home, key, stem):
    with docs._slot():
        raw = docs._download(key)
        content = "% arXiv:" + key + "\n" + docs._tex(raw)
    if len(content.encode()) > docs._TEXT_LIMIT:
        raise RunError("TeX 文本过长")
    return _save(home, raw, stem + ".tex", content, "https://arxiv.org/src/" + key, format="tex")


def _pdf(home, key, stem, url):
    with docs._slot():
        raw = docs._arxiv("pdf/" + key) if key else _public_pdf(url)
    pdf = docs.parse_pdf(raw)
    if key and pdf["arxiv"] and pdf["arxiv"] not in (key, re.sub("v[0-9]+$", "", key)):
        raise RunError("PDF 编号与论文版本不匹配")
    return _save(home, raw, stem + ".pdf.txt", pdf["content"], url, pages=pdf["pages"], format="pdf")


def fetch(home, key):
    """Prefer the matching TeX source. A PDF-only result still supports normal reading."""
    if not isinstance(key, str) or len(key) > 2048:
        raise RunError("请提供论文编号或公开 PDF 链接")
    number = identifier(key)
    try:
        if not number:
            if not _url(key):
                raise RunError("请提供 arXiv 编号或公开 HTTPS 论文地址")
            title = urlsplit(key).path.rsplit("/", 1)[-1].removesuffix(".pdf") or "paper"
            stem = re.sub("[^a-zA-Z0-9_-]", "-", title[:70]).strip("-") or "paper"
            file = _pdf(home, None, stem, key)
            return dict(title=title[:180], url=key, arxiv="", authors=[], summary="", files=[file])
        item = _metadata(number)
        version = item["arxiv"]
        stem = "arXiv-" + version.replace("/", "-")
        files = []
        try:
            files.append(_tex(home, version, stem))
        except _ERRORS + (RunError,):
            pass  # An author can upload only a PDF.
        try:
            files.append(_pdf(home, version, stem, "https://arxiv.org/pdf/" + version))
        except _ERRORS + (RunError,):
            if not files:
                raise
        return dict(item, files=files)
    except _ERRORS as exc:
        raise RunError("论文暂时无法下载，请检查来源或直接上传原文") from exc
