# Tenon Agent API

程序可以通过 `tenon call` 或 `tenon_runtime.Session` 操作同一运行。两个入口共用[工具目录](../tenon_runtime/tools.py)、[授权规则](../tenon_runtime/roles.py)和[执行逻辑](../tenon_runtime/session.py)。本文示例适用于 `tenon-lean 0.21.0`，启动、预算、等待和恢复见 [CLI](CLI.md)。

- [用 Python 完成一次证明](#用-python-完成一次证明)
- [发现工具和参数](#发现工具和参数)
- [会话与权限](#会话与权限)
- [从计划到核验](#从计划到核验)
- [并发更新与错误恢复](#并发更新与错误恢复)
- [读取事件与交付](#读取事件与交付)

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
| 规划 | `plan.show` 返回 `goals`。`plan.next`、`plan.check` 和 `verify.status` 返回含 `state`、`ready`、`blocked` 的报告。`task.context` 读取目标与工作区，`view="parent"` 支持 `offset` |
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

## 并发更新与错误恢复

**把 `revision` 和 `base` 成对传递。** 前者标记草稿修订，后者标记声明、依赖与编译环境。预览的 `text` 含完整上下文，`first_proof_line` 标出证明正文的起始行。传给 `proof.edit` 的 `proof` 只含正文。多模块候选还需提供 `parts`，每项为 `{"decl":"完整声明名","body":"正文"}`。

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

需要逐项检查传递公理依赖时，可用[面板 HTTP API](https://github.com/Shealizon/Tenon-Panel/blob/main/docs/API.md#公理审计与交付说明)的 `POST /api/projects/delivery`。传入 `{"id":"运行ID","action":"axioms"}`，先核对 `checked` 和 `total`，再检查各项的 `custom`、`sorry` 和 `paths`。
