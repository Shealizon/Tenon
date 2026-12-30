# Tenon 工作区与 Agent API

本机用户可直接通过 `tenon_runtime.Workspace` 管理工作区。项目参与者可以通过 `tenon call` 或 `tenon_runtime.Session` 操作同一运行。两个入口共用[工具目录](../tenon_runtime/tools.py)、[授权规则](../tenon_runtime/roles.py)和[执行逻辑](../tenon_runtime/session.py)。本文示例适用于 `tenon-lean 0.23.1`，启动、预算、等待和恢复见 [CLI](CLI.md)。

- [本机工作区与角色会话](#本机工作区与角色会话)
- [管理接口速查](#管理接口速查) · [异步任务与恢复](#异步任务与恢复)
- [用 Python 完成一次证明](#用-python-完成一次证明)
- [发现工具和参数](#发现工具和参数)
- [会话与权限](#会话与权限)
- [从计划到核验](#从计划到核验)
- [并发更新与错误恢复](#并发更新与错误恢复)
- [读取事件与交付](#读取事件与交付)

## 本机工作区与角色会话

两个 Python 入口都由 `tenon-lean` 提供。项目、Pilot、知识库、核验与后台任务均可由本地进程直接调用。Panel 可选，负责浏览器展示、交互和文件选择。CLI 与 Panel 可共用同一个 [数据目录](CLI.md#环境检查)。

| 调用者 | 使用的接口 | 授权范围 |
| --- | --- | --- |
| 本机用户或受信任的本机程序 | `Workspace.open(home)`，对应 [工作区命令](CLI.md#独立工作区) | 自己的工作区和有权管理的项目。可跨项目操作。不能传参与者凭据，设置了 `TENON_TOKEN_FILE` 时拒绝打开 |
| 项目参与者或受托智能体 | `Session.open(run_id, ...)`，对应 `tenon call` | 由登记的身份、角色、任务、Lean 工程和当前状态共同限定。`session.tools()` 列出可用工具 |

`Session` 的 `workspace` 参数是运行内的 Lean 工程名。`owner` 是项目角色，不授予操作其他项目、账户或全局文献库的权限。接入外部模型时只向它提供获授权的 `Session` 工具，工作区操作由用户端在核对项目、范围和费用后执行。

### 用 Python 管理项目

下面的脚本在新目录创建暂停的项目，保存一份参考资料，等待入库并导出阶段报告。全程无需模型或面板，基础工程需要相应的 Lean 工具链。请保存输出的目录、运行 ID 与批次 ID 以便续查。

```python
from pathlib import Path
from tempfile import mkdtemp
from uuid import uuid4
from tenon_runtime import Workspace

home = Path(mkdtemp(prefix="tenon-demo-"))
ws = Workspace.open(home)
request = uuid4().hex
project = ws.call(
    "project.create", request_id=request, title="加零",
    problem="证明任意自然数 n 满足 n + 0 = n。", system_env="basic",
    max_agents=2, budget={"max_turns": 20}, start=False,
)
run = project["id"]
print(home, run)
view = ws.call("project.snapshot", run=run)
print(view["state"], view["actions"])
if view["budget_editable"]:
    ws.call("project.budget", run=run, version=view["budget"]["version"],
            changes={"max_turns": 30})

notes = home / "notes.md"
notes.write_text("# 加零\n定理 1 对任意自然数 n，n + 0 = n。", encoding="utf-8")
receipt = ws.call(
    "reference.batch", run=run, request_id=uuid4().hex,
    items=[{"action": "upload", "file": ws.attachment(notes)}],
)
print(receipt["job"])
result = ws.wait("reference.batch", receipt, run=run, timeout=120)
for item in result["items"]:
    if item["state"] != "done":
        raise RuntimeError(item["error"] or result["state"])
    print(ws.call("reference.detail", run=run, id=item["result"]["id"])["title"])

graph = ws.call("project.graph", run=run, node=view["goal"], dependencies=True)
print([(g["id"], g["proof_status"]) for g in graph["nodes"]])
name, content = ws.call("project.export", run=run, kind="report")
with (home / name).open("xb") as out:
    out.write(content)
```

`Workspace.open()` 省略 `home` 时使用默认数据目录。`call("域.操作", **参数)` 将关键字参数传给对应的本地操作，`action` 保留给内部路由。一般返回字典或列表。`project.export` 和 `preset.export` 返回文件名和字节串。`attachment(path)` 将 UTF-8 文本或 PDF 转为附件对象，大小上限分别为 10 MiB 和 32 MiB。`partial=True` 可用于资料入库时保留未完全提取的 PDF。

### 管理接口速查

下表中项目操作传 `run=run`，命题使用稳定的 `goal` ID。修改前重读快照。操作失败时应核对权限、当前状态和版本，不应自动放宽预算、重发已接收请求或覆盖其他客户端的修改。

| 操作 | 参数与处理 |
| --- | --- |
| `project.list`、`project.snapshot`、`project.summary` | 分别读取项目列表、交互快照和报告摘要。`project.graph` 可传 `node`、`dependencies=True`、`dependents=True`、`depth=2`。返回的 `nodes` 按稳定 ID 去重 |
| `project.create`、`project.edit` | 新建可传 `files=[ws.attachment(path)]`、`preset={"id": key, "version": n}` 或 `system_env="basic"`。`start=True` 异步准备并启动，`id` 仅表示受理。`project.template` 提供配置和 `editable`，尚可编辑时按创建字段提交完整配置，避免把只读字段传回 `project.edit` |
| `revision.info`、`revision.revise` | 已启动的用户委托等 `can_edit` 后传最新 `version`、`state`、新 `problem` 和 `keep=[原目标ID]`。`keep=[]` 请求重新形式化。`revision.view` 按历史版本查原委托 |
| `project.control`、`project.update` | 前者按快照的 `actions` 选择 `request`，传 `expected_state` 防止过期操作。后者一次改一项，如 `favorite=True`。`project.budget`、`project.mode`、`project.models` 用各自的 `version` 与 `changes` |
| `connection.authorize` | 使用 `connection.list` 返回的连接 `id` 和当前 `version` 显式请求授权。macOS 复查新进程的访问权限后返回公开的连接列表。拒绝时由用户决定何时重试，禁止轮询此操作 |
| `connection.discover`、`connection.codex_refresh` | 前者只读探测。后者传 `connection.list` 的 `version`，检测当前 Codex 账号并更新模型与思考强度列表。返回格式与 `connection.list` 一致。失败保留上次结果，不自动切换已选模型 |
| `settings.show`、`connection.list`、`collection.list` | 分别查新项目默认值、模型连接和项目分组。连接及分组写操作传最新 `version`。永久清理先 `purge.preview`，经明确确认后在同一个 `Workspace` 实例用返回的 `token` 调 `purge.confirm` |
| `feedback.issue`、`feedback.write` | 前者传 `id` 读取讨论或传 `search` 检索。后者创建时提供 `title` 和 `detail`，更新时带上 `id` 和刚读取的 `revision`。详见[反馈协作](Feedback.md#参与讨论)。 |
| `pilot.settings` | 传 `thread` 查看当前对话。若返回 `settings.transfer`，向用户说明新连接及历史文字的使用范围，取得明确确认后将该对象和当前连接下的 `session_model`、`session_effort` 一起传回。设置、对话或最后一条消息变化时请重新确认。 |
| `pilot.send`、`pilot.read` | `message` 为问题。续聊传 `thread`，提供稳定的 `request_id` 支持重试。主页省略 `run`，项目对话每次传原 `run`。`pilot.search` 用 `query` 搜索命题。确认委托用 `pilot.confirm_draft` 加 `thread` 与最新卡片的 `proposal`，默认暂停 |
| `reference.list`、`reference.batch` | 省略 `run` 使用全局库。项目批次需显式指定运行。`reference.identify` 用 `text` 拆分题录。`reference.copy` 用 `id` 和 `**{"from": "@library"}` 复制到项目。见 [批次动作和重试](CLI.md#资料批次) |
| `library.list`、`library.read` | `blocks[].id` 指向项目的声明块。`library.source`、`library.definitions` 按 `goal` 取源码或定义。`preset.list` 列出共享预设，传 `run` 可查看项目使用的版本 |
| `project.export`、`preset.export` | `run=run, kind="readable"` 导出已验收的单工作区工程。使用 `preset.export` 时传已发布的 Tenon 预设的 `id` 和整数 `version`。两者都在临时目录改写模块名和导入，重新构建后比对签名、公理与实际引用，仅在成功时返回 ZIP |
| `preset.import`、`preset.audit` | `source="directory", path=str(root)` 导入源码快照。用 `id`、`version` 与 `mode="full"` 独立核验。交付后整理使用 `preset.prepare`，核对差异后 `preset.publish`。恢复历史 `preset.restore` 同时传目标 `version` 和当前 `base` |
| `delivery.axioms`、`delivery.note` | 前者读取交付证据和公理路径。后者要传匹配的 `fingerprint`，会调用 Owner 补写缺失的说明。整轮验收用 `Session.call("delivery.show")` 的 `accepted` 判断 |

**项目模型。** 新建时可用 `models.default` 和 `efforts.default` 设置项目默认值，用同名角色键单独指定模型和强度。未修改的系统角色配置会随项目保存。已创建的项目用 `project.models` 提交 `changes` 和 `efforts`，其中角色模型设为 `null` 表示跟随项目，`changes.default=null` 重新载入当前系统模型。所有角色受同一连接约束。已结束项目仅展示最后保存的配置，历史请求以日志为准。

**证明依赖。** `project.snapshot` 的 `proof_dependencies` 单独列出已核验的复用节点和调用边。使用预设创建的项目会固定版本、源码摘要与公开声明，核验时核对实际调用的模块及签名。匹配的节点含 `preset`，可用 `project.graph` 双向追踪并通过 `library.source` 查看源码。复用节点只读，不计入委托目标。旧项目缺少调用记录时不会按名称补边。

Pilot 的模型切换边界、授权与上下文范围见[模型接入与会话切换](Pilot-connections.zh-CN.md)。

**主页命题链接。** Pilot 用 `[[project:RUN_ID:claim:KEY]]` 引用项目命题。客户端按每条消息的 `claim_refs` 生成跳转。项目内仍用 `[[claim:KEY]]`。主页旧消息仅在其来源项目均可查阅且命题唯一时提供链接。

### 异步任务与恢复

`ws.wait(operation, receipt, interval=0.25, timeout=None, **params)` 轮询已受理的操作。超时以秒计，默认无限等待，超时抛出 `RunError`。等待超时或关闭客户端不会撤销这些任务。重开客户端后用下表中的查询操作获取回执，再决定是否继续等待。

| 可等待的提交 | 重连查询与等待参数 | 结果判断 |
| --- | --- | --- |
| `pilot.send`、`pilot.organize` | `pilot.read` 传 `thread=receipt["thread"]["id"]`。项目内等待要保留 `run` | `status` 为 `idle` 或 `error` 时返回。检查 `error` 和最后一条 Pilot 消息，操作卡仍需确认 |
| `reference.batch`、`reference.batch_retry` | `reference.batch_status` 传 `job=receipt["job"]`，等待使用同一资料库 `run` | `state` 为 `completed` 时逐项检查，`interrupted` 可按原 `job` 恢复未完成项 |
| `preset.audit` | `preset.audit_status`，查询传原 `id`、`version`。可用 `receipt` 查询同一快照的指定核验记录，省略时返回最新一次及 `history` 摘要。同一工作区同时只核验一个预设 | 查看 `state`、`mode`、`errors` 和 `rows`。系统环境 `ready`、指定声明通过和全工程通过各有不同范围 |

以上三种查询结果本身也可以传给 `wait`。`project.create`、`project.control` 等操作独立通过项目快照或 `tenon wait --run ID` 跟踪。下例接续上面的脚本，重新打开工作区核验基础 Lean 环境。

```python
ws = Workspace.open(home)
systems = ws.call("preset.systems")["systems"]
basic = next(s for s in systems if s["id"] == "basic")
key = {"id": basic["id"], "version": basic["version"]}
ticket = ws.call("preset.audit", **key)
audit = ws.wait("preset.audit", ticket, timeout=120, **key)
print(audit["state"])
```

要使用 Pilot，先配置可用模型。以下操作会发出模型请求，适合按需执行。

```python
ticket = ws.call("pilot.send", run=run, message="概述这个项目的委托。", request_id=uuid4().hex)
thread = ticket["thread"]["id"]
reply = ws.wait("pilot.send", ticket, run=run, timeout=300)
if reply["status"] == "error":
    raise RuntimeError(reply["error"])
print([m["text"] for m in reply["messages"] if m["role"] == "pilot"][-1:])
```

## 用 Python 完成一次证明

在已安装核心的 Python 环境中执行下面两段命令，需要 Lean 4.35.0 和 Lake。示例创建独立临时目录，用 CLI 准备暂停的工程，再由本地 Python 程序提交 `rfl`。全程不发送模型请求。

```sh
export TENON_HOME="$(mktemp -d)"
run_json=$(tenon start --problem '证明任意自然数 n 满足 n + 0 = n。' \
  --system-env basic --goal zero --owner human --paused --json) &&
id=$(printf '%s\n' "$run_json" | python -c 'import json, sys; print(json.load(sys.stdin)["id"])') &&
tenon role grant --run "$id" --name local --grant manager --json &&
tenon proof declare --run "$id" --role manager --task zero \
  --file Main/AddZero.lean --decl Demo.addZero \
  --header 'theorem Demo.addZero (n : Nat) : n + 0 = n := by' --json &&
tenon role grant --run "$id" --name local --grant prover --task zero --json
```

`zero` 是目标 ID，`Demo.addZero` 是 Lean 声明全名。基础环境的 Lake 模板构建 `Main.+`，模块放在 `Main/` 目录下。管理者固定声明头，证明者只提交 `:= by` 之后的正文。

```sh
python - "$id" <<'PY'
import sys
from tenon_runtime import Session

run_id = sys.argv[1]
with Session.open(run_id, role="prover", task="zero") as worker:
    draft = worker.call("proof.read")
    print(worker.call("lean.goals")["goals"])
    saved = worker.call(
        "proof.edit",
        proof="rfl",
        revision=draft["revision"],
        base=draft["base"],
        check=True,
    )
    check = saved["check"]
    if not check["ok"]:
        raise SystemExit(check.get("error") or str(check["diagnostics"]))
    receipt = worker.call(
        "proof.submit",
        revision=saved["revision"],
        base=saved["base"],
    )
    print(receipt)

with Session.open(run_id) as owner:
    result = owner.call("delivery.show")
    for item in result["items"]:
        print(item["goal"], item["status"], item["evidence"].get("decl"))
    if not result["accepted"]:
        raise SystemExit("请检查交付清单与计划状态")
PY
```

预期输出包含 `zero proved Demo.addZero`。该例只有一个待证目标，提交后触发正式核验、下游检查与整体验收。多目标项目需回到 `plan.next` 处理其他分支。临时目录由当前终端的 `TENON_HOME` 指向，可用 `tenon list --json` 查看。

## 发现工具和参数

在目标机器读取当前安装版本的目录，按角色和任务选择工具。`tenon tools --all --json` 可离线列出当前版本的工具。工具可见性还受实际授权、任务状态和工作区影响。

```sh
tenon tools --all --json
tenon tools --run "$id" --json
tenon tools --run "$id" --role prover --task zero --json
```

输出是对象数组。下面是 `proof.edit` 的目录条目。

```json
{
  "name": "proof.edit",
  "roles": ["prover"],
  "description": "保存证明草稿，可选在同一版本上试检",
  "writes": true,
  "requires_task": true,
  "parameters": {
    "proof": {"type": "string"},
    "revision": {"type": "integer"},
    "parts": {
      "type": "array",
      "items": {
        "type": "object",
        "required": ["decl", "body"],
        "properties": {"decl": {"type": "string"}, "body": {"type": "string"}},
        "additionalProperties": false
      }
    },
    "base": {"type": "string"},
    "check": {"type": "boolean"}
  },
  "required": ["proof"]
}
```

- 客户端按 `name` 查找工具。将 `parameters` 用作每个字段的类型定义，`required` 单独列出必填字段。`requires_task` 表示还要提供路由参数 `task`。`workspace` 可由任务绑定推断，多个候选工作区无法唯一定位时需指定。
- `writes` 标记工具对运行的修改。读操作也可能写入调用记录、保存诊断或启动 Lean 服务。调用前按实际角色限定可用工具，在宿主程序中绑定运行、身份和授权范围。
- 使用 JSON 参数原名。CLI 子命令把下划线改为连字符，例如 `as_role` 对应 `--as-role`。`tenon call` 的 `--args` 和 `--input` 互斥，`--input -` 从标准输入读取一个对象。`task`、`workspace` 可走独立参数或对象字段，各提供一次。

下面三条命令返回相同的计划视图，可在前面的示例运行上测试。

```sh
tenon plan show --run "$id" --task zero --json
tenon call plan.show --run "$id" --args '{"task":"zero"}' --json
printf '%s\n' '{"task":"zero"}' | tenon call plan.show --run "$id" --input - --json
```

生成函数参数描述时，先把授权目录转为 JSON Schema。下例由宿主绑定任务，将读取到的接口版本作为下次增量查询的游标。

```python
from tenon_runtime import Session


def inspect_task(run_id, goal, since=""):
    with Session.open(run_id, task=goal) as session:
        tools = {t["name"]: t for t in session.tools()}
        spec = tools["task.context"]
        schema = {
            "type": "object",
            "properties": spec["parameters"],
            "required": spec["required"],
            "additionalProperties": False,
        }
        options = {"view": "interfaces"}
        if since:
            options["since"] = since
        return schema, session.call("task.context", **options)
```

工具还执行目录以外的语义检查。例如 `lean.search` 要求 `query` 和 `queries` 恰选一个，`plan.route` 的子目标需要声明结构校验。仅暴露当前任务实际需要的子集，返回结果时保留字段类型。

## 会话与权限

```text
Session.open(run_id=None, *, home=None, actor=None, role=None,
             token=None, task=None, workspace=None)
session.tools(*, task=None, workspace=None)
session.call(name, /, *, task=None, workspace=None, **args)
session.close()
```

以上为签名。`name` 是位置参数，`session.call("actor.register", name=..., kind=...)` 中的关键字 `name` 属于工具。调用返回可序列化为 JSON 的 Python 值。建议使用 `with`，连续试检可复用本会话的 Lean 服务。关闭后需要新建会话。

`home` 的默认规则见 [CLI 环境检查](CLI.md#环境检查)。只有一个运行时可省略 ID。会话默认以创建运行的本地用户 `local` 和 `owner` 角色打开。一次会话选择一个角色，权限逐次检查。调用时省略 `task`、`workspace` 会使用会话默认值。`scope.show`、`scope.assign`、`delivery.show` 属于整轮操作，需要不带任务和工作区的会话。

| 角色 | 工作与权限 |
| --- | --- |
| `owner` | 本地 Owner 管理授权、运行和决定。受托 LLM Owner 整理委托并查询进度和结果 |
| `manager` | 设计依赖图，登记声明，派发和收回任务，调整路线 |
| `prover` | 在被授权的任务上编辑草稿、试检和提交候选 |
| `observer` | 查阅授权范围内的计划、声明、草稿与日志 |
| `verifier` | 由运行器执行正式核验，`verify.run` 限此角色 |
| `doctor` | 调度器根据受阻记录请求诊断，角色没有工具权限 |

`role.list` 列出本轮授权，`role.tools` 对应 `session.tools()`。本地 Owner 可以通过 `role.grant` 为 `human`、`program`、`llm` 类型的参与者授予 `manager`、`observer` 或 `prover`。授予 `prover` 需要具体 `task`。若授权同时限定工作区和目标，两者应在同一条授权内匹配。`role.revoke` 按相同角色和范围收回授权。

以下示例为外部阅读器授予临时权限，再按同一范围撤销。令 `id` 指向本地拥有的运行，`reviewer` 为该运行中尚未登记的名称。

```sh
key_dir=$(mktemp -d)
tenon actor register --run "$id" --name reviewer --kind program \
  --token-out "$key_dir/reviewer.key" --json
tenon role grant --run "$id" --name reviewer --grant observer --task zero --json
tenon call plan.show --run "$id" --task zero --actor reviewer --role observer \
  --token-file "$key_dir/reviewer.key" --json
tenon role revoke --run "$id" --name reviewer --grant observer --task zero --json
```

CLI 为 `--token-out` 独占创建权限为 `0600` 的新文件。Python 的 `actor.register` 返回一次明文 `token`，交给受控存储。外部用户通过 `Session.open(..., actor="reviewer", role="observer", token=凭据内容)` 读取，CLI 接受 `--token-file` 或 `TENON_TOKEN_FILE`。令牌仅在对应运行内有效。将密钥文件放在工程和日志之外。

### 运行控制

- `owner.call("decision.resolve", number=1, state="approved", note="…")` 记录用户对 `D-001` 的同意，否决时传 `state="rejected"`。记录后等待另行恢复。
- `owner.call("run.control", request="drain")` 请求交接后暂停。其他请求有 `pause`、`resume`、`stop` 和 `recheck`。调用返回当前状态。要等待交接完成，用 `tenon wait --run "$id" --json`。恢复时的附加参数和状态前提见 [CLI 故障处理](CLI.md#故障处理)。

## 从计划到核验

建议的调用顺序是先读范围与可做目标，再查所选分支的直接前提。每次改变依赖或提交候选后，重新查询根计划。

| 操作 | 工具与约定 |
| --- | --- |
| 接件 | `scope.show` 读取委托，未固定时可能返回 `null`。`scope.assign` 固定一次 `items`、`assumptions`、`instruction`。新建并启用自动接件的项目中，每项含 `goal`、`statement`、`start`、`end` 和可选 `short_name`。TeX 行号从 1 起，两端均包含，无 TeX 时填两个 0。已有计划传空数组 |
| 规划 | `plan.show` 返回 `goals`。`plan.next`、`plan.check` 和 `verify.status` 返回含 `state`、`ready`、`blocked` 的报告。`task.context` 读取目标与工作区，`view="parent"` 支持 `offset`。本项规划者可用 `view="history"`、`query` 和 `offset` 分页查找允许的历史候选 |
| 建图 | `plan.split` 提交 `via` 和 `children`，`extend=true` 追加直接依赖。新目标给 `id`、`statement`，已有目标复用 ID。`plan.bind` 用 `ref="工作区#节点ID"` 绑定已有证明 |
| 固定声明 | `proof.declare` 接受 `file`、`decl`、`header` 及可选 `modules`。声明头以 `:= by` 结束。`plan.route` 可同时登记一层声明与依赖 |
| 分工 | `task.assign` 将已固定声明且当前可证明或合成的任务交给 `agent`，附 `instruction`。`task.release` 交回尚未提交的分工并保留草稿。`task.propose` 提交建议，`task.block` 和 `task.resume` 登记或解除阻碍 |
| 反驳 | `task.refute` 保留原命题，另建否定目标。否定证明正式通过后，对父目标调用 `plan.replan`，用 `via` 与替代 `children` 改线，保留其他有效前提 |
| 查询资料 | `source.read`、`source.search` 按行、标签或章节查委托原文。按需用 `include=["statement","proof","refs"]` 选择陈述、证明和引用 |
| 查询文献 | `reference.list`、`reference.search`、`reference.index`、`reference.read` 查询项目资料，长文按 `next_cursor` 续读。`reference.acquire` 可能联网获取公开文献，`reference.annotate`、`reference.cite` 记录注释与引用 |
| 查源码 | `file.list`、`file.read`、`file.search` 查工作区相对路径。`lean.search` 检索 `project`、`lean`、`mathlib` 或 `all`，批量 `queries` 为 1–12 项。`lean.definition` 查类型或用 `mode="source"` 展开源码，`depth` 取 0–3。`lean.types` 一次查询 1–24 个名称，按原顺序返回 `results[].type` 或 `error` |
| 试证 | `proof.read` 获取正文与版本。`lean.goals` 查看预览中的目标，`line` 与 `column` 均从 1 开始。`lean.check(proof=...)` 可试检临时正文。`lean.diagnostics` 取匹配当前版本的诊断，缺失时 `result=null` |
| 扩展草稿 | 允许扩展时，`claim.create`、`definition.create` 接受 `decl`、`signature`、`body`。`leanblock.use` 复用已合入声明，`leanblock.reset` 撤回本草稿增加的辅助项 |
| 交付 | `proof.edit` 保存，`proof.submit` 提交。`delivery.show` 读取整轮结论、依据和未完成原因 |

`plan.route` 的 `children` 是完整的本层依赖列表，`steps` 是文字步骤数组，`via` 说明如何合成。已有目标可直接用 ID，新增目标可以携带 `target`，其中包含 `workspace`、`file`、`decl`、`header`。修订路线还需 `reason`。已有声明保持原接口。外部调用 `plan.route`、`task.refute`、`plan.replan` 需要整轮 Manager 权限。

派工前，分层 Manager 可在 `task.context` 的 `manager.matching_statements` 查到同工作区内参数和结论文本相同的已核验声明。Prover 在 `matching_statements` 查看同类提示。键为当前目标 ID 或 `工作区#节点ID`，值为声明全名，最多三项。提示只比较声明文本。核对导入、作用域和类型后，可用 `leanblock.use(decl=全名)` 导入。提交仍检查当前证据、实际调用和全部指定依赖。

同一草稿可用 `leanblock.use(decls=["Main.a", "Main.b"], revision=当前版本, base=当前基准)` 一次新增 1 至 8 个同工作区已核验全名。只填新增项，与 `decl` 二选一。累计最多 8 项。可选的 `revision` 和 `base` 均对应导入前的草稿。任一项无效则整批不写，成功只增加一个版本，需要重新试检。

## 并发更新与错误恢复

从检查点恢复时，Tenon 根据 Lake 的库声明校正尚未发布的自动模块，并同步更新对应的导入和下游检查。库名不明确时需指定实际的库名。手写的下游检查、已发布的证明和固定接口会保留。修复声明后仍需通过原有核验流程。

`stall_assessed` 记录调度资格、有效工作时间、不同退回候选数和最近进展事件。计划中的单项障碍不直接决定运行状态。详见[运行停滞与任务等待](RuntimeProgress.zh-CN.md)。

读取运行日志时，`interface_repaired` 记录声明环境的修复，`branch_reopened` 记录分支恢复。新日志使用 `issue_handled` 表示重新派工、等待、改线或仍然受阻。只有 `issue_resolved` 且 `action=verified` 才表示相应目标和问题来源均已通过核验。旧日志中的 `issue_resolved` 可能只记录了一次派工。项目整体验收以 `verified` 和交付记录为准。

**把 `revision` 和 `base` 成对传递。** 前者标记草稿修订，后者标记声明、依赖与编译环境。预览的 `text` 含完整上下文，`first_proof_line` 标出证明正文的起始行。传给 `proof.edit` 的 `proof` 只含正文。多模块候选还需提供 `parts`，每项为 `{"decl":"完整声明名","body":"正文"}`。

`proof.read` 有两种需要先处理的只读状态。

- 返回 `deferred` 时，原辅助稿在其中保留，`deferred.premises` 列出未完成的前提。条件预览只使用主稿。前提完成后重读草稿，核对并重新试检全部正文。
- 返回 `unavailable_reuse` 时，列表中的声明缺少当前可用的核验证据。此时原稿仍可读，`text` 为空，`first_proof_line` 为 `null`。重新核验依赖后再读取。若明确要撤回本稿增加的全部辅助声明和复用项，可用 `leanblock.reset`。

1. 读取 `proof.read`。若 `stale=true`，先刷新 `task.context` 和相关声明，再按新输入保存全部正文。
2. 将读到的 `revision`、`base` 传给 `proof.edit(check=True)`。保存先于试检。即使 `check.ok=false` 也可能已有新修订，继续使用返回版本。检查 `diagnostics`、`first_goal`、`error_region` 或 `interface_error`，必要时修复声明依赖。
3. 试检成功后用返回的 `revision`、`base` 调 `proof.submit`。省略 `proof` 时提交对应草稿。提交成功后分别读取 `verify.status` 和 `delivery.show`，确认下游检查及最终状态。
4. 调用超时或响应丢失时，先查 `log.query`、`proof.read` 和 `plan.next`，确认已有操作。重复创建、派工或提交可能与已完成的写入冲突。

Python 可从 `tenon_runtime` 导入 `RunError`、`ProofError`。前者常见于身份、参数、状态和草稿冲突，后者常见于工程、声明和核验失败。版本冲突可通过 `getattr(exc, "current", None)` 读取 `revision`、`base`、`stale` 和 `changed`。CLI 对应标准错误中的 `current`。冲突时重新读取并合并，避免覆盖另一位执行者的编辑。

后台调度程序持有运行写锁。外部程序要编辑、构建或运行 Lean 检查时，先 `tenon pause --run "$id" --after-step --wait`，核对 `task.context` 中的 `assignment`。已有明确分工时由当前执行者提交。未分工时，持有该目标 `prover` 授权的程序可以直接试证。收回分工和撤销授权是两项独立操作。

## 读取事件与交付

大计划可用 `task.context(view="interfaces")` 按需读取接口。将返回的 `version` 原样传入下次的 `since`。如果 `delta=false`，以 `interfaces` 替换本地缓存。如果 `delta=true`，合并变更并删除 `removed` 中的目标。游标按运行、参与者、角色、授权范围与任务隔离。

```sh
tenon task context --run "$id" --task zero --view interfaces --json
tenon log query --run "$id" --as-role prover --tool proof.submit --limit 20 --json
tenon delivery show --run "$id" --json
```

`log.query` 只返回工具调用，可按 `task`、`workspace`、`by`、`as_role`、`tool`、`call_id`、`outcome` 筛选。`limit` 默认 100，允许 1–500。下一页的 `after` 使用最后一项的事件 `id`。`outcome` 为 `success`、`denied` 或 `failed`，一次试检可以调用成功但返回 `ok=false`。`duration_ms` 覆盖会话内部各段，`engine_ms` 属于执行耗时，统计时避免重复相加。

要持续消费包含派工、核验、交接、反驳、改线与检查点的完整事件流，使用 [`tenon logs --follow --json`](CLI.md#日志和交付)。汇报交付时逐项引用 `items[].evidence`，保留 `refuted`、`blocked`、`pending` 的区别。只有 `accepted=true` 表示委托清单和根目标均通过且运行已完成。

在本地使用 `ws.call("delivery.axioms", run=run)` 读取传递公理审计。核对 `checked` 和 `total`，再检查各项的 `custom`、`sorry` 和 `paths`。摘要路径的末步可能包含间接引用。

按需调用 `ws.call("delivery.axioms", run=run, goal=goal, axiom="Classical.choice", fingerprint=report["fingerprint"])`，获得一条从交付声明到指定公理的最短引用路径。路径与 `revision` 和 `fingerprint` 对应。每一步的 `source` 标明所属工程或依赖，`via` 表示上一项在类型、证明、定义体或构造子中引用了当前项。路径描述具体实现中的引用，无法据此断言该公理在数学上必需。若本机不支持隔离检查或缺少匹配版本的编译产物，仍可读取审计摘要。

带 `fingerprint` 的路径查询仅检查所选目标，缓存未命中时返回 `unavailable="cache"`。用户选择本地复核后，以相同参数追加 `rebuild=True`。复核期间，同一工作区进程内可用 `ws.call("delivery.axiom-status", run=run, goal=goal, fingerprint=report["fingerprint"])` 读取 `progress`，未运行时为 `None`。重试时仅在来源、工具链和依赖仍匹配时复用上次隔离编译的完整模块。此操作不会调用模型或改变验收记录。

已通过核验的目标在工作区的 `cache/axiom-paths` 保存本地路径记录，最多 256 份，每份最多 128 KiB。记录只供查阅，不参与验收。重启或兼容升级后，交付、核验记录、源码、Lean、依赖和提取程序仍匹配时可复用，`reused` 与 `traced_at` 标明来源和提取时间。清除此目录不影响证明。

省略 `goal` 可找回当前项目、交付指纹和进程内的手动复核。仅当 `progress.manual` 为真且含 `check` 时，可用 `ws.call("delivery.axiom-cancel", run=run, goal=progress["goal"], fingerprint=report["fingerprint"], check=progress["check"])` 请求中止。相同目标的各公理路径共享这一次复核，关闭页面不取消。过期标识不能中止下一次请求，正式核验独立运行。


### 本地项目备份与分享

交互式工作区的所有者可以直接在 Python 中使用 `tenon_runtime.transfer`，无需面板。项目运行中需先暂停。用私有临时文件接收导出，成功后保存到目标位置。

```python
from tempfile import TemporaryFile
from tenon_runtime import transfer

with TemporaryFile() as stream:
    digest = transfer.package(home, run, out=stream)
    result = transfer.unpack(other_home, stream, expected=digest)
    copied_run = result["id"]
```

`out` 为可读写且可定位的空二进制文件，返回 SHA-256 字符串。省略 `out` 的旧接口只返回不超过 128 MiB 的字节串。文件流支持最多 2 GiB，展开后最多 8 GiB 和 32,768 个条目。保留历史计量和验证记录，排除构建缓存、Git 元数据、模型会话和本机登录配置。完整备份预检可返回原项目名 `source_title`。新版将名称保存在 `tenon.json` 的 ZIP 条目注释中，受整包摘要保护，导入时与项目配置核对。旧包只读预览的数据库上限为 64 MiB，配置上限为 1,048,576 个字符，超出时省略名称。完整备份含私人对话、附件和日志，请仅向可信方提供。导入不启动 Lean 或模型，续跑仍需目标工作区配置相应依赖和账号。

用 `transfer.available(home, run)` 查询可分享内容。给 `package` 传入非空 `parts` 生成只读 ZIP，可选 `request`、`lean`、`results`、`references`、`chat` 和 `log`。`unpack(..., readonly=True)` 只校验只读包，返回 `shared`、`files`、`bytes` 和校验后的相对文件名 `entries`，不会登记可续跑的项目。PDF 原件和同名提取文本属于一份资料，文件数量按两项统计。跨设备导入需从可信来源另行取得完整摘要，摘要匹配不证明工程安全。
