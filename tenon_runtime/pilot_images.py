"""Local screenshot store shared by Pilot messages and confirmed feedback."""

import base64
from hashlib import sha256
import os
import re
import stat
import struct
import zlib

from tenon.portable import open_local, owned, private_dir
from .state import RunError


_LIMIT = 4 * 1024 * 1024
_MAGIC = b"\x89PNG\r\n\x1a\n"


def _png(data):
    """Accept only browser-normalized, non-interlaced 8-bit RGB(A) PNGs.
    Drop metadata, profiles, animation and ancillary chunks before hashing."""
    if not isinstance(data, str) or len(data) > (_LIMIT + 2) // 3 * 4:
        raise RunError("单张图片不能超过 4 MiB")
    try:
        raw = base64.b64decode(data, validate=True)
        if len(raw) > _LIMIT or not raw.startswith(_MAGIC):
            raise ValueError
        clean, packed, pos = bytearray(_MAGIC), bytearray(), len(_MAGIC)
        width = height = channels = 0
        while pos < len(raw):
            length, kind = struct.unpack_from(">I4s", raw, pos)
            end = pos + 12 + length
            body = raw[pos + 8 : end - 4]
            if end > len(raw) or zlib.crc32(kind + body) != struct.unpack_from(">I", raw, end - 4)[0]:
                raise ValueError
            if kind == b"IHDR" and pos == len(_MAGIC):
                width, height, depth, color, fmt, filt, interlace = struct.unpack(">2I5B", body)
                if (
                    not 0 < width <= 4096
                    or not 0 < height <= 4096
                    or width * height > 8_000_000
                    or depth != 8
                    or color not in (2, 6)
                    or fmt
                    or filt
                    or interlace
                ):
                    raise ValueError
                channels = 4 if color == 6 else 3
            elif not width:
                raise ValueError
            elif kind == b"IDAT":
                packed.extend(body)
            elif kind == b"IEND" and not length and end == len(raw):
                stride = width * channels + 1
                unzip = zlib.decompressobj()
                pixels = unzip.decompress(packed, stride * height + 1)
                if (
                    not unzip.eof
                    or unzip.unused_data
                    or len(pixels) != stride * height
                    or any(value > 4 for value in pixels[::stride])
                ):
                    raise ValueError
                return bytes(clean) + raw[pos:end]
            elif kind[0] & 32:
                pos = end
                continue
            else:
                raise ValueError
            clean.extend(raw[pos:end])
            pos = end
    except (ValueError, struct.error, zlib.error):
        pass
    raise RunError("图片损坏或格式不受支持，请重新选择图片")


def read_png_file(path):
    """Validate an explicitly selected local PNG using the browser upload rules."""
    with os.fdopen(open_local(path, os.O_RDONLY), "rb") as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise RunError("请选择普通 PNG 文件")
        data = stream.read(_LIMIT + 1)
    if len(data) > _LIMIT:
        raise RunError("单张图片不能超过 4 MiB")
    return _png(base64.b64encode(data).decode("ascii"))


def image_path(home, key, *, section="pilot", create=False):
    if not isinstance(key, str) or not re.fullmatch("[0-9a-f]{64}", key):
        raise RunError("图片编号无效")
    folder = home.resolve() / section / "images"
    if folder.resolve() != folder:
        raise RunError("图片目录不可用")
    if create:
        private_dir(folder)
    if folder.exists() and (not folder.is_dir() or not owned(folder)):
        raise RunError("图片目录不可用")
    return folder / (key + ".png")


def read_bytes(home, key, *, section="pilot"):
    path = image_path(home, key, section=section)
    try:
        with os.fdopen(open_local(path, os.O_RDONLY), "rb") as stream:
            info = os.fstat(stream.fileno())
            if (
                not stat.S_ISREG(info.st_mode)
                or info.st_nlink != 1
                or not owned(stream.fileno(), info)
                or info.st_size > _LIMIT
            ):
                raise ValueError
            data = stream.read(_LIMIT + 1)
        if sha256(data).hexdigest() != key:
            raise ValueError
        return data
    except (ValueError, OSError):
        raise RunError("图片已更改或不可用") from None


def read(home, key):
    return "data:image/png;base64," + base64.b64encode(read_bytes(home, key)).decode("ascii")


def attach(home, data, previous=()):
    """Only keep references present in the specific message being edited."""
    images = data.get("images", [])
    existing = {f["image"]: f for f in previous}
    keep = data.get("keep_images", list(existing))
    if (
        not isinstance(keep, list)
        or not isinstance(images, list)
        or any(not isinstance(key, str) or key not in existing for key in keep)
    ):
        raise RunError("无效的图片选择")
    if len(keep) + len(images) > 4:
        raise RunError("每条消息最多附 4 张图片")
    refs = {k: existing[k] for k in keep}
    incoming = [_png(item) for item in images]
    for image in incoming:
        key = sha256(image).hexdigest()
        path = image_path(home, key, create=True)
        try:
            with os.fdopen(open_local(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL), "wb") as out:
                out.write(image)
        except FileExistsError:
            read(home, key)
        refs[key] = {"image": key}
    return list(refs.values())
