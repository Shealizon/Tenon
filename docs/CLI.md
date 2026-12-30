# Tenon 命令行

适用于 `tenon-lean 0.23.1`。本文使用 macOS 或 Linux 终端。Python 客户端、工具参数和外部程序接手见 [Agent API](API.md)。

| 目标 | 从这里开始 |
| --- | --- |
| 只用核心管理项目、对话和知识库 | [独立工作区](#独立工作区) · [资料批次](#资料批次) · [Lean 预设与导出](#lean-预设与导出) |
| 检查本机、试跑 Lean | [环境检查](#环境检查) |
| 把问题或论文交给多名 Agent | [创建一次运行](#创建一次运行) |
| 控制成本、并发和进度 | [调度与预算](#调度与预算) · [控制运行](#控制运行) |
| 接收事件并判断结果 | [日志和交付](#日志和交付) · [退出码](#退出码) |
| 排查中断、恢复项目 | [故障处理](#故障处理) |
| 自己编辑 Lean，或让当前 Agent 直接写证明 | [文件工作流](#文件工作流) · [Python 端到端示例](API.md#用-python-完成一次证明) |

## 独立工作区

只安装 `tenon-lean` 即可使用下列命令。Tenon 管理项目、Pilot、各证明角色、资料与预设、调度和核验。Panel 提供浏览器交互、图形布局和本机文件选择。两者指定相同 `TENON_HOME` 即可共享数据，无需启动 HTTP 服务或迁移项目。

**本机用户**通过工作区命令管理自己的数据。**受托参与者**用 `tenon tools --run "$id" --json` 查授权，再用 `tenon call` 或对应工具命令。指定 `--actor`、`--role`、`--token-file` 或 `TENON_TOKEN_FILE` 时不能调用本机管理命令。Python 对应 [Workspace 与 Session](API.md#本机工作区与角色会话)。

### 创建与查看

下面在一次性目录创建暂停的委托，使用基础 Lean 环境，不发模型请求。正式工作时使用自己的数据目录，每项新委托分配独立的 `request_id`。

```sh
export TENON_HOME="$(mktemp -d)"
tenon project list --json
run_json=$(tenon project create --title '加零' --system-env basic \
  --problem '证明任意自然数 n 满足 n + 0 = n。' --input - --json <<'JSON'
{"request_id":"docs_new_project_001","max_agents":2,"budget":{"max_turns":20}}
JSON
) &&
id=$(printf '%s\n' "$run_json" | python -c 'import json,sys; print(json.load(sys.stdin)["id"])') &&
tenon project snapshot --run "$id" --json
tenon graph --run "$id" --node problem --dependencies --dependents --depth 2 --json
tenon library list --run "$id" --json
tenon project summary --run "$id" --json
```

`project create` 使用工作区默认设置。可重复给 `--file` 附加论文，或通过 `--input 文件`、`--input -` 传 JSON 对象。提交编号为 16–80 位字母、数字、下划线或连字符，重试同一次提交时保留编号和全部参数。加 `--start` 会移交后台准备并在就绪后启动证明，可能消耗模型额度。收到 `id` 后通过 `project snapshot` 查看 `state`、`actions`、`integrity`。已有计划、手动 Owner 等场景见 [创建一次运行](#创建一次运行)。

| 目标 | 命令与判断 |
| --- | --- |
| 浏览证明 | `graph` 省略节点返回全图。`--node` 接受稳定 ID 或显示编号，`--dependencies` 看依赖，`--dependents` 看引用者。省略 `--depth` 追到底，`0` 只看自身。用 `proof_status` 区分正式通过、条件通过、证伪和未证明 |
| 查 Lean 源码 | `library read --id 声明块ID` 读取 `blocks[].id` 对应的代码。`library source --goal 目标ID` 与 `library definitions --goal 目标ID` 按命题查询。注意 `truncated` 与 `limits` |
| 修改委托 | 初始工程仍可编辑时用 `project template` 查看原配置，`project edit` 提交完整的创建参数。已开始的用户委托先暂停交接，等 `revision info` 的 `can_edit=true`，用 `revision revise` 提交 `version`、`state`、`problem` 和要保留的 `keep` 目标 ID 数组。`revision view --version N` 查看历史 |
| 管理运行 | `project update` 每次改一个字段，如 `{"favorite":true}`。`project control` 接受 `{"request":"drain","expected_state":"running"}` 等当前 `actions` 允许的操作。`project budget`、`project mode`、`project models` 分别传 `version` 和 `changes`，版本取快照的 `budget.version`、`mode_version`、`models.version` |
| 分组与清理 | `collection list` 查询组和版本，`collection move` 按版本批量移动。`purge preview --run "$id"` 查看永久删除范围，`purge delete` 必须在交互终端再次确认。仅整理列表可用 `project update` 归档 |

上表项目命令均带 `--run "$id"`。例如，首次创建的示例预算版本为 `0`，下面将累计上限改为 30。遇到版本冲突应重读快照，核对差异后再决定是否提交。

```sh
printf '%s\n' '{"version":0,"changes":{"max_turns":30}}' |
  tenon project budget --run "$id" --input - --json
```

### Pilot 与模型

```sh
tenon settings show --json
tenon connection list --json
tenon pilot settings --json
tenon pilot list --json
tenon pilot search '加零' --run "$id" --json
```

- `settings save` 设置新项目默认值。`connection login codex` 引导设备登录。使用 API 时通过 `connection save --input -` 从标准输入传连接配置和密钥，避免写入参数或历史。先读 `connection list` 的 `version` 与 `choices`，再用 `connection defaults` 选择同一连接下的模型。
- `tenon pilot` 进入连续对话，`/exit` 退出。省略 `--run` 使用主页对话。项目内使用 `tenon pilot ask '列出未证明依赖' --run "$id" --detach --json`，保存返回的 `thread.id`。用 `tenon pilot read --thread "$thread" --run "$id" --json` 查进度，`pilot cancel` 请求取消。发送会使用模型，不加 `--detach` 默认等待。
- 收到委托卡后核对范围、附件、环境和预算。经用户确认，使用 `tenon pilot confirm "$proposal" --thread "$thread" --json` 提交主页对话中最新的 `card.proposal`。默认创建暂停项目，明确要求开始时再加 `--start`。其他操作卡使用对应确认接口。

`connection discover` 主动探测本机可用的模型。常规轮询只需 `connection list`。`project events --before N` 按事件编号向前翻页，`project activity` 查询 Owner 的活动，`project index` 读取命题索引，`project doctor` 检查项目。暂停时用 `project quota` 刷新订阅额度。以上项目操作均带 `--run "$id"`。读取已验收的 Lean 证明用 `library accepted --run "$id" --goal 目标ID`。

### Codex 会话隔离

面板、CLI、Pilot 和证明角色使用当前 Tenon 工作区的独立 Codex 目录。新工作区运行 `tenon connection login codex`，在浏览器完成设备授权。旧版「跟随本机」用户也需独立登录一次。已在 Tenon 内登录的用户可继续使用原目录。个人 Codex App 的登录、模型缓存与会话不会被导入。用 `tenon connection list --json` 检查 `codex_login`。退出可用 `tenon connection codex_logout --version "$version"`，版本号取列表中的 `version`。

桌面启动和检测到 Codex CLI 升级时，Tenon 会在后台刷新当前 Codex 连接的模型列表。独立运行时用 `tenon connection refresh --json` 手动刷新。检测失败会沿用上次成功的列表。刷新保留已设置的默认模型、角色模型、项目及对话选择。原模型未列出时，可在设置中另选模型。只读查询可用 `tenon connection discover --json`。

同一身份重新授权时保留历史。优先按账号及工作区 ID 识别，旧版协议缺少 ID 时使用邮箱和工作区名的摘要。无法识别身份时使用新目录。旧检查点能找到原工作线程时直接复用，找不到时根据任务、草稿和核验反馈重建。旧线程查询失败不会消耗模型请求预算。原始聊天记录留在原处。

```sh
tenon codex-history --json
tenon codex-history --personal --json
tenon codex-history --personal --apply --limit 100 --json
tenon codex-history --personal --undo "$batch" --json
```

默认仅预览 Tenon 自己的历史。显式指定 `--personal` 才会整理个人 `~/.codex` 下旧版 Tenon 创建的对话。仅匹配客户端标识与工作目录相符的独立线程，跳过最近一小时更新、仍在运行、已置顶、命名、分组、手动参与或有父子关联的对话。已结束的项目与失效临时任务可归档。个人目录中仍可用的 Pilot、暂停或状态不明的任务移到「Tenon」，缺少原始文件的历史任务移到「Tenon · 历史」以保留分页记录。

索引只读，变更通过 Codex 服务执行。每批操作返回批次号 `batch`，回执保存在工作区的 `codex-history`，只含目录摘要、分组编号和操作标识。撤销时使用同一目录和同一批次号，跳过用户已重新归类的条目。若服务不支持当前索引版本或无法恢复原始文件，请保留回执和历史目录。

### 系统保存与仅本次使用

[凭据说明](Credentials.md) 列出了各平台的存储方式。常规连接默认使用 `storage=system`。需要临时使用时，在 `connection save` 的 `connection` 对象里指定 `"storage":"session"`。新建时可省略 `key`，选为默认连接后，用以下方式向当前命令输入临时密钥。

```text
tenon --session-key resume --run RUN_ID --wait
tenon connection revoke --id CONNECTION_ID --version VERSION --json
```

交互终端会隐藏输入。自动化调用可用父进程的匿名管道传入首行。不要把密钥写入参数、脚本、环境变量或重定向文件。临时密钥可供此命令启动的模型任务使用。再次启动 CLI、重启面板或从另一进程发起任务时需重新输入。撤销操作立即停用本地授权并保留连接设置。若返回 `remove_failed`，还需在系统凭据服务中清除残留项。要再次使用已撤销的连接，编辑连接并保存新密钥。

### macOS 钥匙串

桌面包内置 `Tenon Credentials`。单独安装核心时，首次使用已保存的 API 密钥会用 Xcode Command Line Tools 在本机编译并签名同一程序。Codex 登录和无密钥的本地连接不需要这个组件。

旧版连接第一次使用时，先运行 `tenon connection list --json`，取目标连接的 `id` 和最外层的 `version`，再执行下列命令。面板内的等效操作是「设置 → 账号与模型 → 编辑连接 → 重新授权」。

```sh
tenon connection authorize --id "$connection_id" --version "$version" --json
```

核对旧连接的服务地址。若 macOS 请求授权，请核对程序 `Tenon Credentials` 与条目 `Tenon API`。仅在信任该程序并允许后台持续使用此条目时选择「始终允许」。命令会在新进程中静默复查权限，不会发起付费测试。程序签名变化或钥匙串重新上锁后可能需要重新授权。授权后可用 `tenon resume --run "$id"` 继续已暂停的证明。

普通调用禁用钥匙串交互。每个核心进程对同一连接复用专用进程，空闲约 120 秒后回收，连续使用满 5 分钟后下次请求重新获取授权状态。在途请求可完成，换钥与删除后新请求必须重新取得有效引用。密钥留在系统钥匙串和专用进程内，连接列表仅返回 `has_key`。本地拒绝保留尝试记录，计零 Token，不扣请求预算。服务商返回的 HTTP 错误仍按实际请求记录。

### 资料批次

`reference shelf` 查询全局资料库。`reference upload --file 论文.pdf`、`reference identify --input -`（传 `{"text":"…"}`）等工作区操作默认使用全局库，指定 `--run "$id"` 改为项目资料。`reference list --run "$id"`、`reference search` 等原有角色工具仍遵守运行授权。

```sh
tenon reference batch --input - --wait --json <<'JSON'
{"request_id":"paper-demo","items":[
  {"action":"upload","file":{"name":"notes.md","content":"# 加零\n定理 1 对任意自然数 n，n + 0 = n。"}},
  {"action":"import","item":{"title":"Notes on addition"},"metadataOnly":true}
]}
JSON
tenon reference batch_status --job paper-demo --json
tenon reference shelf --query '加零' --json
```

每批 1–4096 项，支持 `recognize`、`import`、`upload`、`copy`、`parse`、`deep`。`metadataOnly` 只保存题录，联网检索、下载或 Pilot 深度解析可能产生额外开销。返回 `job` 表示已接收。`completed` 仍可能包含失败项，逐项查看 `items[].state`、`error`、`result.id` 和 `result.parsed`。省略 `--job` 查询最近批次，`reference batch_retry --job paper-demo --wait --json` 只处理未成功项。查询和重试使用原资料库。将全局文献加入项目时用 `reference copy --run "$id" --id 文献ID --input -`，传 `{"from":"@library"}`。

自动解析本地 TeX 时，可在 `upload` 的 `file.bibfiles` 传入同批书目，例如 `[{"name":"refs.bib","text":"@misc{a,title={A}}","keys":["a"]}]`。每份 TeX 最多附带 64 个文件，合计 8 MiB，每个文件最多 1 MiB、200 条。只匹配 TeX 声明的文件名和引用键，可选的 `keys` 进一步限定允许关联的键。此步不联网，也不读取 TeX 中的路径。`auto:false` 时跳过。

`upload` 返回的 `existing` 表示复用已有资料，`newFile` 表示本次确实加入了新的原件。查看 `result.bibfiles[]` 中的 `name`、原件 `digest`、已关联的 `keys` 和新增数 `added`。书目出错时保留正文并返回 `error`。

同名文件或同键内容冲突时，工作区 API 返回 `conflict:true`。在同一资料库用 `reference.bibpreview` 传入 `id`、`digest`、`name`、`text` 和可选的 `keys`，核对 `changes`。向 `reference.bibfile` 提交同一文件、选定的键和返回的 `revision`。人工校正项保持原样，替换保留已确认的匹配或解除记录。版本过期时重新核对。不传 `revision` 只能补入缺项。

### Lean 预设与导出

```sh
tenon preset systems --json
tenon preset list --run "$id" --json
printf '%s\n' '{"id":"basic","version":"4.35.0"}' |
  tenon preset audit --input - --wait --json
tenon export --run "$id" --format report --output "$TENON_HOME/activity.zip" --json
```

系统预设版本取 `systems[].version`。`ready` 表示系统环境可用。要核验现有源码，将 `{"source":"directory","path":"/绝对工程路径"}` 或 `{"source":"github","url":"公开仓库地址"}` 传给 `tenon preset import --input - --json`。从 `preset list` 取预设 ID 和整数版本，使用 `tenon preset audit --id "$preset" --version "$version" --mode full --wait --json`。还可选 `quick` 或 `target --target 声明名`。已发起的核验用 `preset audit_status` 和同一 ID、版本查收。可加 `--receipt 记录号` 查阅指定记录，记录号取自发起结果或 `history`。快速编译保留之前完整核验的记录。检查 `state`、范围、跳过项和诊断。`static`、`partial`、`failed` 均不能视作完整核验通过。

已交付工程可先用 `tenon preset preview --run "$id"` 预览依赖闭包。`tenon preset prepare --run "$id" --scope direct --name 名称` 直接准备新预设，`foundational`、`all`、合并已有预设或自动命名会调用整理智能体。检查 `diff`，用 `preset contents --token "$token"` 查看文件列表，确认后用 `preset publish --token "$token"` 发布。`preset restore` 以历史 `version` 和当前 `base` 创建一个新版本。

用 `tenon delivery axioms --run "$id" --json` 读取已有 Lean 核验记录，核对 `checked`、`flagged` 和各目标的公理依赖。指定报告中的 `goal` 和公理可按需追踪内核最短引用路径。

```sh
tenon delivery axioms --run "$id" --goal "$goal" --axiom Classical.choice --json
```

路径查询使用本机已安装的对应版本 Lean 和 macOS 隔离环境。首次加载大型 Mathlib 工程可能需要数十秒。同进程内会复用同版结果，无需重新终验。

仅当 LLM Owner 的已完成、已受阻或含精确否定判定且带本次停止标识的暂停交付缺少说明时，可用 `delivery note --run "$id" --fingerprint "$fingerprint"` 请求补写，会消耗模型预算。指纹取本次交付的 `fingerprint`。`export` 支持工程 `project`、报告 `report`、两者 `bundle`，以及 `tex`、`pdf`、`full` 和带 `-stats` 的变体。`--output` 不覆盖已有文件。报告可在暂停时导出，工程导出需检查 `project summary` 的 `can_export`。

已验收的单工作区工程可用 `tenon export --run "$id" --format readable --output project.zip`。已发布的 Tenon 预设可用 `tenon preset export --id "$preset" --version "$version" --output preset.zip`。两者均按声明名整理自动生成的模块，在独立目录重新执行默认 Lake 构建，检查下游调用并比对声明、公理和直接引用。大型 Mathlib 工程可能耗时较长。核验失败时不写出 ZIP，可用 `--format project` 取得保留原模块名的项目副本。外部导入的预设仍仅支持隔离核验。

## 可选桌面面板

安装面板后，直接运行 `tenon` 会打开浏览器。再次启动复用同一工作区的服务。仅需查看运行时使用 `tenon monitor --open`。面向智能体的后台命令如下。

```sh
tenon desktop --detach --no-browser --json
tenon desktop --status --json
```

返回值包含 `running`、`pid`、`url`、`reused` 和 `version`。使用 `tenon desktop --stop` 关闭交互面板。启动和停止可以用同一个 `--home` 选择工作区。独立托管的证明任务继续运行。

## 环境检查

在[已安装核心](../README.md)的 Python 环境执行。`tenon` 和 `python -m tenon_runtime` 指向同一入口。`python -m tenon` 提供文件工作流。

```sh
python -c 'from importlib.metadata import version; print(version("tenon-lean"))'
tenon --help
tenon tools --all --json
tenon list --json
```

查询工具目录和管理计划只需 Python。编译、核验与准备运行还需要 Lean 和 Lake。首次安装示例工具链时，使用 [Elan](https://github.com/leanprover/elan) 执行 `elan toolchain install leanprover/lean4:v4.35.0`。在核心仓库根目录运行 `bash examples/compose.sh` 会创建临时工程，完成两项 Lean 核验，输出 `result · 完成`。该[脚本](../examples/compose.sh)不调用模型。

准备自动运行时再检查连接。

```sh
tenon models --json
tenon doctor --json
```

- `models` 给出 `defaults`、`choices` 和 `labels`。不指定 `--model` 时，启动命令读取当前数据目录的默认模型和角色配置。显式选型应使用 `choices` 中的标识。
- `doctor` 返回 `ok`、`python`、`sqlite`、`home`、`lean`、`lake`。使用 Codex 时还检查可执行文件、版本和登录状态，可用 `--codex` 指定路径。纯 API 配置返回 `api_hosts`，此处只检查本地配置和工具，未向服务商发起试算。`doctor --run ID` 用于检查具体运行。

数据目录依次取 `--home`、`TENON_HOME`、`$XDG_STATE_HOME/tenon`。未设置 XDG 目录时使用 `~/.local/state/tenon`。多个终端或 Agent 共享任务时，保存并传递**数据目录与运行 ID**。临时演示可先执行 `export TENON_HOME="$(mktemp -d)"`，新目录会使用独立的项目列表和模型设置。

## 创建一次运行

下例先准备独立工程，停在 `paused`。在同一终端继续使用 `$id`。`--max-responses 20` 是本例的响应上限。

```sh
run_json=$(tenon start \
  --problem '证明任意自然数 n 满足 n + 0 = n。' \
  --system-env basic --owner llm --max-agents 2 \
  --lean-slots auto --max-responses 20 --paused --json) &&
id=$(printf '%s\n' "$run_json" | python -c 'import json, sys; print(json.load(sys.stdin)["id"])') &&
tenon status --run "$id" --json
```

`start` 每次创建一个新 ID。若调用超时，先用 `tenon list --json` 检查是否已经创建。已有运行直接查询或续跑。

| 输入 | 用法 |
| --- | --- |
| 自然语言 | `--problem '…'`。`--goal` 可指定根 ID |
| TeX 主文件 | `--paper cases/logic.tex`。可同时加 `--problem '只证明定理 1'` 限定范围 |
| 已有计划 | `--plan plan.json`。可用 `--goal` 选子目标，重复 `--workspace` 带入相对计划目录的工程 |
| 任务模板 | `--case 模板目录`，目录中需有 `case.json` |

新问题和论文默认使用 `--owner llm`，由 Owner 整理交付范围。已有计划和模板默认使用 `--owner human`。后者让用户直接对接 Manager，运行 `resume` 后仍会使用模型。

新问题和论文可选以下环境之一。

- `--system-env basic` 使用 Lean 4.35.0 基础工程。
- `--system-env mathlib` 使用同版本已准备的 Mathlib 预设。使用 `tenon preset systems --json` 查看是否就绪，首次可用 `tenon preset install mathlib --json` 联网准备。
- `--environment 路径` 复制已有 Lake 工程和依赖。若还指定 `--toolchain`，应与工程的 `lean-toolchain` 一致。

系统预设与自选工程互斥。未显式选环境时，CLI 根据问题文本是否要求 Mathlib 查找本机依赖。对依赖 Mathlib 的 TeX 论文宜显式选择环境。

`tenon preset install mathlib --json` 在 Lake 命令失败、超时或安装阶段文件操作失败时退出码为 2。标准错误的 JSON 在 `error` 外附带 `diagnostic`，只含阶段 `stage`、原因 `reason` 和可选的 Lake 实际退出码 `exit_code`。超时或本地文件错误不填退出码。调用 `presets.dispatch` 时可从异常的 `diagnostic` 或 `progress` 回调中带 `cleaning=true` 的记录读取这些字段，记录不含命令原文、路径或网址。

- 阶段有 `deps`、`build`、`index`、`download`、`unpack`、`verify`、`publish`。下载和解压可并行，明确的失败摘要优先于最后一次进度。
- 原因有 `locked`、`access`、`space`、`path_too_long`、`network`、`timeout`、`command`、`io`。`command` 表示命令失败、原因未知，`io` 表示其他本地文件错误。

## 调度与预算

在首次启动模型前核对问题、允许的假设、模型连接与预算。`start` 去掉 `--paused` 或执行 `resume` 会启动后台调度，可能消耗模型额度。

未指定 `--codex` 时，项目在启动和续跑时按当前环境查找 Codex CLI，优先使用 `TENON_CODEX`。Windows 会先查找 Tenon 安装的工具，再查找 PATH。显式指定的 CLI 路径保持固定。老版本导入的示例、其恢复副本和有创建请求记录的委托也会跟随当前环境，无法判断来源的旧路径保持原样。切换 CLI 保留项目模型和会话归属检查。

```sh
tenon budget --run "$id" --json
tenon concurrency --run "$id" --json
tenon mode --run "$id" --json
tenon resume --run "$id" --json
```

| 控制项 | 含义 |
| --- | --- |
| `--strategy auto` | 按规模与任务进展选择证明策略。也可选 `solo` 整组直证、`grouped` 关联分组、`hierarchical` 分层协作或 `direct` 按依赖逐项证明 |
| `--mode economy` | 默认经济模式。`fast` 在自动策略下更早并行拆组，对困难分支可尝试备选路线 |
| `--max-agents N` | 1–8，默认 4。多角色共享模型请求名额，等待和工具执行释放名额 |
| `--lean-slots auto` | Lean 核验和草稿试检共用队列，按负载调节。可设 1–8，JSON 中 `0` 代表自动 |
| `--attempts N` | 每个目标连续试证次数，默认 3 |
| `--timeout N`、`--lean-timeout N` | 单次模型调用、单次核验命令的超时秒数，分别默认 300、1200 |

macOS 上，同一用户的兼容内核共用本机资源队列。在面板的「设置 → 证明运行 → 本机共享资源」中，模型总并发可设为 1–16，未配置时为 4。单个项目仍受 `--max-agents` 和模型连接上限约束。Lean 总上限可设为自动或 1–8，环境准备一次放行一项。系统文件或内存资源紧张时，新的请求会排队。资源恢复后，调度器逐步增加名额。

运行中可用 `tenon concurrency --run "$id" --max-agents 3 --lean-slots auto` 调整名额，用 `tenon mode --run "$id" --mode fast` 改变后续调度。策略在创建时选择。

预算参数可传给 `start` 或 `budget`。例如 `tenon budget --run "$id" --max-responses 30 --json` 将本轮累计上限改为 30，只变更指定项。调整后若项目处于暂停状态，仍需另行 `resume`。

| 参数 | 计量 |
| --- | --- |
| `--max-turns N` | 自动请求总次数，含重试，默认 60。发送前明确因本地协议不兼容而拒绝的请求不计次，已发送或发送情况不明的请求仍计次 |
| `--max-responses N` | 成功返回结构化响应的次数 |
| `--max-tokens N` | 本轮累计 Token，已有在途请求仍会结算 |
| `--max-api-cents N` | 按本机价格配置估计的自动 API 请求费用，单位为人民币分 |
| `--min-remaining-percent N` | 任一订阅窗口的剩余百分比达到或低于该值时暂停，范围 1–100 |

任一限制触发即暂停新请求。除 `--max-turns` 外，各项可用 `off` 关闭。程序读取 `budget --json` 的 `turns`、`responses`、`tokens`、`api_cents`、`in_flight`、`hit` 与 `reason`。若 `token_complete=false` 或 `api_incomplete=true`，对应计量缺失，保留未知状态。

Codex 和 [OpenCode Go](https://opencode.ai/docs/console/go#usage) 支持订阅保留。Go 共用 5 小时、每周、每月三个窗口，按最低剩余比例控制派工。查看 `budget --json` 的 `quota_provider`、`quota_fresh` 和 `windows`，过期记录仅供参考。正常运行中查询结果最多复用 30 秒，已发出的请求仍会结算。设置下限后，无法取得完整有效的额度就暂停新请求。其他 API 连接保留配置但不执行订阅下限，可单独设置请求或费用上限。

## 控制运行

以下操作按当前状态选用。除 `list` 外，表中命令都应附带 `--run "$id"`。

| 命令 | 作用 |
| --- | --- |
| `tenon list --json` | 枚举运行。记录损坏时可能仅返回 `id`、`state=damaged` 和提示 |
| `tenon status --json` | 读取 `id`、`state`、`goal`、`project`、`config`、`detail`、`pid` 及 `progress.ready/blocked` |
| `tenon agents --json` | 查看角色、分工与调用次数 |
| `tenon send '补充要求'`、`tenon messages --json` | 异步发消息，随后读取答复 |
| `tenon chat '当前缺哪条引理？'` | 等待答复。后台空闲时只读查询也会请求模型 |
| `tenon decisions --json` | 取待决策条目。用户决定后执行 `tenon approve D-001` 或 `tenon reject D-001 --note '理由'`。`--resume` 可在处理后立即恢复 |
| `tenon pause --after-step --wait` | 等在途任务交接后暂停。去掉 `--after-step` 可请求尽快暂停 |
| `tenon resume --json` | 恢复同一运行。`--wait` 可阻塞至暂停或结束 |
| `tenon wait --json` | 单独等待已启动的后台进程退出 |
| `tenon stop --wait` | 结束本轮并保留记录。`stopped` 和 `completed` 都不能直接续跑 |
| `tenon review --json` | 汇总策略、预算、交接、条件核验、工具耗时、问题与交付结果。并行计时之和可能大于实际经过时间 |
| `tenon review --responses --run "$id" --json` | 只读核对模型请求、各次用量增量、工具回执和输入稿号。可按任务、稿号及请求触发原因汇总 |

响应明细只按明确标识关联。一次模型请求可以包含多次用量更新，`samples` 列出累计计数的增量。`uncached_tokens` 为输入扣除缓存后再加输出。多个输入稿号共用一次响应时，汇总行的稿号为空，明细保留各次工具操作。旧记录、跨缺口的增量和无法消歧的回执见 `unmatched` 和 `flags`。`accounted` 仅表示已观测的总量可对账，`complete` 还要求没有已知计量或关联缺口。缺少记录的部分无法估算。

项目启动以后，用户若希望看图，可在核心的同一 Python 环境中按需[安装面板](https://github.com/Shealizon/Tenon-Panel/blob/main/README.zh-CN.md#手动安装)。`tenon monitor --run "$id" --detach --json` 返回 `url` 和 `pid`，默认只读。`--open` 打开浏览器，`--edit-budget` 允许调整预算，`--interactive` 开启项目管理与交互。已有项目无需重建。

## 日志和交付

```sh
tenon logs --run "$id" --after 0 --follow --json
tenon scope show --run "$id" --json
tenon plan next --run "$id" --json
tenon delivery show --run "$id" --json
```

`logs --json` **每行一个 JSON 事件**。按 `id` 递增，每行包含 `id`、`time`、`kind`、`agent`、`data`。消费者处理成功后保存该 ID，下次传 `--after 已处理ID`，只收取更大的编号。`--follow` 追到后台暂停或退出时结束，重新运行后可从保存的游标继续。只查工具调用时用 `tenon log query --run "$id" --tool proof.submit --json`，结果是数组。

区分三种进度。

1. **运行状态**看 `status.state`。`starting/running` 表示后台活动，`pausing/stopping` 表示正在交接，`paused` 查看预算、等待条件和暂停原因，`waiting` 查看决策，`blocked` 查看[持续无实质进展的判定记录](RuntimeProgress.zh-CN.md)，`failed/interrupted` 检查运行记录。
2. **证明计划**看 `plan next` 或 `plan check` 的 `state`、`ready[]`、`blocked[]`。`ready[].id` 可作为工具的 `--task`。`scope show` 在委托固定前可以是 `null`，此时自动接件的交付数组也可能为空。
3. **交付结论**看 `delivery show`。`items[]` 按委托列出 `goal`、`statement`、`status`、`plan_state`、`reason`、`header` 和 `evidence`。逐项状态为 `proved`、`refuted`、`blocked` 或 `pending`。`counts` 只列出现过的状态。

`all_answered` 表示每项都有证明或反驳。`all_proved` 要求清单非空、全部证明并且根目标完成。**只有 `accepted=true` 才表示整轮验收通过**，它同时要求 `all_proved=true` 和 `state=completed`。`validation=lean` 检查 Lean 核验和实际引用，`reviewed` 还要求原文复核。

## 退出码

| 命令范围 | 退出码语义 |
| --- | --- |
| 普通运行查询、工具调用、后台启动 | `0` 表示命令执行成功。继续检查 `state`、`ok`、`check.ok` 或 `accepted` |
| `wait`、`start --wait`、`resume --wait` | `0` 完成，`3` 暂停或等待决定，`1` 其他未完成状态。正常完成等待的 `pause --wait` 和 `stop --wait` 返回 `0` |
| `doctor`、`repair` | 检查结果 `ok=false` 时返回 `1`，可从标准输出读取检查结果 |
| 运行命令的参数、授权或调用错误 | `2`。使用 `--json` 时运行层异常通常在标准错误输出 `{"error":"…"}`，版本冲突可附带 `current`。参数解析器也可能输出纯文本帮助 |
| 文件模式 `plan check 路径`、`tree 路径 --pending`、`verify 工程` | `1` 分别对应未完成、仍有待办、核验或下游调用失败。`check` 透传编译进程退出码 |

程序应分开读取标准输出与标准错误。即使退出码非零，等待和检查命令也可能返回有效 JSON。`tenon plan check --run "$id" --json` 是运行查询，判断计划完成应读取 `state == "done"`。

## 故障处理

- **请求预算耗尽**。用 `budget --json` 找到触发项。用户允许追加请求后可用 `resume --run "$id" --extra-turns 10`，其他预算仍独立生效。
- **模型会话失效**。`resume --run "$id" --fresh-task prover:目标ID` 只重建一个角色会话，`--fresh-agents` 重建全部。两者互斥，均保留已有证明。
- **分支阻塞**。`resume --run "$id" --plan-task 目标ID` 可单独恢复没有自身阻塞、尚未派工的开放 Manager 分支。对已固定委托、无在途任务、有受阻项且没有待做项的 `paused/blocked` 项目，可单独重验已有成果。
- **本地重验**。`resume --run "$id" --recheck` 不调用模型，不接受追加预算或重建会话参数。预算耗尽时，草稿和声明基准仍一致的候选可按原稿重验。修订仅涉及历史复用要求且证明已齐备时，可直接重新终验。运行控制须包含 `recheck`，最终交付仍须通过 Lean、下游调用和当前委托要求。
- **记录异常**。先用 `tenon doctor --run "$id" --json` 读取 `issues` 和 `warnings`。需要修复时使用 `tenon repair --run "$id" --json`。`doctor --run "$id" --evaluate` 分析本地记录并写入反馈库，用 `tenon feedback report --run "$id"` 读取。
- **保存与恢复**。让后台交接并释放写锁后，`tenon checkpoint --run "$id" --json` 返回 `checkpoint`。`checkpoint --list` 列出可选版本。`tenon restore --run "$id" --checkpoint "$checkpoint" --json` 恢复到新运行，返回新 `id` 和 `source_run`，省略 `--checkpoint` 使用最新版本。新副本需要重新核对参与者和授权。

## 文件工作流

直接维护计划文件和 Lake 工程时使用位置参数。运行工具使用 `--run`。同名的 `plan`、`verify`、`review` 命令由入口自动分派。设置了 `TENON_TOKEN_FILE` 或需要明确选择文件模式时，使用 `python -m tenon`。

下面是一段完整的手动拆分示例，仅写入临时目录。继续绑定与合成可参照 [examples/compose.sh](../examples/compose.sh)。

```sh
work=$(mktemp -d)
plan="$work/plan.json"
tenon plan init "$plan" result '对任意自然数 a,b，(a+b)+1=(b+a)+1。' --lean-only
tenon plan split "$plan" result <<'JSON'
{
  "via": "对加法交换律两边应用 Nat.succ。",
  "children": [{"id":"swap","kind":"leaf","statement":"对任意自然数 a,b，a+b=b+a。"}]
}
JSON
tenon plan next "$plan" --all --json
```

| 返回的动作 | Agent 的下一步 |
| --- | --- |
| `split` | 按 `path` 回看父目标，用 `via` 写合成方法。子项可引用已有 ID 或 `相对工作区#节点ID`。追加前提用 `plan split --extend`。`group` 只用于目录 |
| `prove`、`compose` | 用 `plan draft` 生成节点 JSON，送入 `tree 工程 --add -` 后用 `plan bind` 绑定。`compose` 要在父证明中实际调用 `inputs` 指向的声明 |
| `verify`、`repair`、`connect`、`mismatch` | 检查 `target`、`declaration`、`reason`。用 `check 工程 文件 --edit '改动说明'` 试检，再用 `verify 工程 --plan 计划路径 --brief` 核验。`--downstream` 从标准输入读取节点 ID 到下游 Lean 用例的 JSON 映射 |
| `review` | 对照原文、量词、前提与结论。将节点 ID 到具体复核意见的 JSON 对象传给 `attest 工程 --accept` 或 `--reject` |
| `blocked`、`waiting` | `plan block 计划路径 目标ID '缺口'` 登记原因。继续其他可做分支，具备条件后用 `plan resume 计划路径 目标ID` 解除阻塞 |
| `done` | 回到根运行 `tenon plan check "$plan" --json`。关注额外的原文复核时可加 `--reviewed` |

`plan init` 默认要求原文复核，`--lean-only` 采用 Lean 核验与实际引用。每次变更后从根重新取 `plan next`。同一工程内也可用 `plan batch` 接收目标 ID 到声明全名的 JSON 映射，为同一文件批量准备父子节点，再通过 `tree --add -` 登记。多人分工时由一人维护计划，每个工作区同一时间由一人写入。分工表形如 `{"alice":{"workspace":"Demo","goals":["swap"]}}`，用 `plan next "$plan" --team team.json --worker alice --all --json` 按范围筛选。

连续试改可用 `tenon hot 工程 文件` 复用 Lean 会话。`tenon review 工程 --json` 查看工程操作，`tenon replay 工程 操作序号 新目录` 还原该次操作后的文件，`tenon replay 工程 操作序号 --input` 取回该次输入。

### Reading prior drafts

The local owner can use `proof previous` to inspect the latest retained long draft.
Use `--revision N` for a specific archived multi-file source. This read never edits a draft.
Check `current_revision`, `requested_revision` (if supplied), `previous.revision` and
`immediate`. The default long draft may be several versions older. Only `history=bundle`
includes the complete archived source and `source_hash`. A legacy `body_only` result
is never substituted for an explicit revision. A missing source returns `previous=null`
with `not_archived`, `no_long_draft` or `unavailable`. A damaged archive is an error.
Neither an archive nor a digest implies successful verification.
