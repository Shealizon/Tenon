"""Windows Credential Manager for Tenon's per-user generic credentials."""

import ctypes as c
from functools import lru_cache

from .codex import CredentialError
from .state import RunError

_last_error = getattr(c, "get_last_error", None)
_GENERIC = 1
_LOCAL_MACHINE = 2  # Same user, same computer, no roaming.
_NOT_FOUND = 1168
_NO_SUCH_LOGON_SESSION = 1312
_MAX_BLOB = 5 * 512


class _Credential(c.Structure):
    # CREDENTIALW, with FILETIME as two DWORDs (including on 32-bit Windows).
    _fields_ = [
        ("Flags", c.c_uint32),
        ("Type", c.c_uint32),
        ("TargetName", c.c_wchar_p),
        ("Comment", c.c_wchar_p),
        ("LastWritten", c.c_uint32 * 2),
        ("CredentialBlobSize", c.c_uint32),
        ("CredentialBlob", c.c_void_p),
        ("Persist", c.c_uint32),
        ("AttributeCount", c.c_uint32),
        ("Attributes", c.c_void_p),
        ("TargetAlias", c.c_wchar_p),
        ("UserName", c.c_wchar_p),
    ]


@lru_cache(maxsize=1)
def _api():
    api = c.WinDLL("Advapi32.dll", use_last_error=True, winmode=0x800)  # Search System32 only.
    api.CredWriteW.argtypes = [c.POINTER(_Credential), c.c_uint32]
    api.CredReadW.argtypes = [c.c_wchar_p, c.c_uint32, c.c_uint32, c.POINTER(c.POINTER(_Credential))]
    api.CredDeleteW.argtypes = [c.c_wchar_p, c.c_uint32, c.c_uint32]
    api.CredFree.argtypes = [c.c_void_p]
    api.CredFree.restype = None
    return api


def _failed(op):
    error = _last_error()
    if error == _NO_SUCH_LOGON_SESSION:
        raise RunError(CredentialError.WINDOWS_SESSION)
    if op == "set":
        raise RunError("无法保存 API 密钥，请检查 Windows 凭据管理器")
    if op == "delete":
        if error == _NOT_FOUND:
            return
        raise RunError("无法删除旧密钥，请检查 Windows 凭据管理器")
    if error == _NOT_FOUND:
        raise RunError(CredentialError.MESSAGES[1])
    raise RunError("无法访问 Windows 凭据管理器，请检查当前登录会话")


def access(target, op, key):
    """Never cache the blob. A rotation or revocation applies at the next acquisition."""
    api = _api()
    if op == "set":
        if len(key) > _MAX_BLOB:
            raise RunError("Windows 凭据管理器最多支持 2560 字节，请改用仅本次使用")
        buf = c.create_string_buffer(key.encode("ascii"))
        item = _Credential(
            Type=_GENERIC,
            TargetName=target,
            UserName="Tenon",
            Persist=_LOCAL_MACHINE,
            CredentialBlob=c.addressof(buf),
            CredentialBlobSize=len(key),
        )
        try:
            if not api.CredWriteW(c.byref(item), 0):
                _failed(op)
        finally:
            c.memset(buf, 0, c.sizeof(buf))
    elif op == "delete":
        if not api.CredDeleteW(target, _GENERIC, 0):
            _failed(op)
    else:
        result = c.POINTER(_Credential)()
        if not api.CredReadW(target, _GENERIC, 0, c.byref(result)):
            _failed(op)
        try:
            item = result.contents
            size = item.CredentialBlobSize
            if not item.CredentialBlob or not 0 < size <= _MAX_BLOB:
                raise RunError(CredentialError.MESSAGES[1])
            try:
                return c.string_at(item.CredentialBlob, size).decode("ascii")
            finally:
                c.memset(item.CredentialBlob, 0, size)
        finally:
            api.CredFree(result)
