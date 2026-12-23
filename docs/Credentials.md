# 模型连接与系统凭据

Tenon Core 在本机管理模型连接。CLI 和面板使用同一套连接操作。保存的连接记录含服务地址、模型、存储方式与随机引用。模型的 API Key 不写入连接配置、命令行参数、运行日志或工程。

## 选择存储方式

| 方式 | 适用场景 | 行为 |
| --- | --- | --- |
| 系统保存 | 经常使用的连接、后台任务 | 由当前用户的系统凭据服务保管，按连接和服务地址取用 |
| 仅本次使用 | 公用设备、缺少凭据服务的服务器、临时试用 | 密钥保存在进程内存中。启动受信任的 Tenon 工作进程时通过管道交接。工作进程可独立运行至任务结束 |

需要无人值守运行时，先用将要运行任务的系统账户配置连接。系统服务不可用、凭据丢失或被锁定时，Tenon 停止取用密钥。可主动重新授权或改用临时密钥。系统保存失败不会转成文件存储。

修改密钥后，新请求按新的密钥引用获取凭据。撤销授权移除本机连接的密钥，保留连接和模型设置。在途请求可能仍然完成。如果密钥曾泄露，请同时在服务商处吊销密钥。系统账户、设备或服务地址变化时需要重新配置。

## 各平台

**macOS**　保存的密钥由专用的 `Tenon Credentials` 进程读取。普通请求禁止弹窗。首次使用旧条目、系统钥匙串重新上锁或程序签名变更后，可能需要[手动授权](CLI.md#macos-钥匙串)。授权前请确认服务地址、程序名和 `Tenon API` 条目。只允许一次时，后台进程仍可能没有权限。只有在信任该应用并需要持续访问时才选择「始终允许」。[Apple 关于更新后重新授权的说明](https://support.apple.com/zh-cn/guide/keychain-access/kyca1331/mac)

**Windows**　系统保存使用当前登录用户的 [Windows 凭据管理器](https://learn.microsoft.com/zh-cn/windows/win32/api/wincred/ns-wincred-credentialw)。每个条目以 `Tenon/API/` 开头，绑定连接、提供商和服务地址。凭据仅保存在本机，不随账户漫游。单条 API Key 上限为 2,560 字节。每次请求前读取当前凭据。服务账户和交互登录的用户可能无法共享凭据。使用不同 Windows 账户运行 Tenon 时需要单独配置。

通过 SSH 登录 Windows 时，网络登录会话可能[没有可用的凭据集](https://learn.microsoft.com/zh-cn/windows/win32/api/wincred/nf-wincred-credwritew)。遇到错误 1312 时，请在 Windows 桌面登录后重新打开 Tenon 并重试。需要继续使用 SSH 时，可主动选择「仅本次使用」。请勿把密钥写进脚本或命令行参数。

**Linux**　需要可用的 Secret Service 会话和 `secret-tool`。Debian 系统可安装 `libsecret-tools`。后台读取使用 [search](https://manpages.debian.org/bookworm/libsecret-tools/secret-tool.1.en.html) 查询已解锁的条目。旧版未绑定地址的密钥需要先核对服务地址并主动执行「重新授权」。没有桌面密钥环时可以改用临时模式。

Windows 和 Linux 上的系统保存用于保护静态凭据。调用模型时，密钥会短暂进入 Tenon 工作进程。请使用受信任的本机账户和服务地址。

## macOS 发布维护

本地构建和独立 CLI 默认使用临时签名。保持凭据程序源码、编译工具链与签名参数一致可减少本地升级时程序身份的变化。无法保证所有系统或工具链更新都沿用旧授权。

正式发布时，在 Tenon-Panel 仓库向桌面打包脚本显式传入 [Developer ID Application](https://developer.apple.com/help/account/certificates/create-developer-id-certificates) 证书的 40 位 SHA-1 指纹。签名私钥保留在打包机器上。

```sh
python3 scripts/build_desktop.py --mac-identity "$CERTIFICATE_SHA1"
```

此选项签署凭据程序与桌面包。凭据程序固定使用 `io.github.shealizon.tenon.credentials`。使用相同团队的有效签名，并在升级时对照两个版本的指定要求。签名或时间戳验证失败会中止打包。首次从临时签名切换到正式签名可能需要重新授权。此步骤不包含 Apple 公证。

## 隔离验收

在已安装 Core 的虚拟环境中运行测试，无需启动面板。默认测试用本地替身检查地址变更、密钥大小、错误处理、并发读取和签名选项。真机检查会在本机凭据服务中写入随机测试项并在结束时清理，不发模型请求。

Windows PowerShell 下运行以下命令进行四个并发读取者、换钥和删除的本机检查。

```powershell
$env:TENON_TEST_VAULT = "1"
try { python -I -B tests/test_credential_platforms.py SystemVault }
finally { Remove-Item Env:TENON_TEST_VAULT }
```

Linux 下执行 `TENON_TEST_VAULT=1 python3 -I -B tests/test_credential_platforms.py SystemVault`。macOS 用 `TENON_TEST_KEYCHAIN=1 python3 -m unittest tests.test_credentials.Credentials.test_native_loopback` 在临时连接上检查并发、换钥与撤销。
