# Tenon 命令行

适用于 `tenon-lean 0.21.0`。本文使用 macOS 或 Linux 终端。Python 客户端、工具参数和外部程序接手见 [Agent API](API.md)。

| 目标 | 从这里开始 |
| --- | --- |
| 检查本机、试跑 Lean | [环境检查](#环境检查) |
| 把问题或论文交给多名 Agent | [创建一次运行](#创建一次运行) |
| 控制成本、并发和进度 | [调度与预算](#调度与预算) · [控制运行](#控制运行) |
| 接收事件并判断结果 | [日志和交付](#日志和交付) · [退出码](#退出码) |
| 排查中断、恢复项目 | [故障处理](#故障处理) |
| 自己编辑 Lean，或让当前 Agent 直接写证明 | [文件工作流](#文件工作流) · [Python 端到端示例](API.md#用-python-完成一次证明) |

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
- `--system-env mathlib` 使用同版本已准备的 Mathlib 预设。首次准备可在[面板](https://github.com/Shealizon/Tenon-Panel)的 Lean 环境中完成。
- `--environment 路径` 复制已有 Lake 工程和依赖。若还指定 `--toolchain`，应与工程的 `lean-toolchain` 一致。

系统预设与自选工程互斥。未显式选环境时，CLI 根据问题文本是否要求 Mathlib 查找本机依赖。对依赖 Mathlib 的 TeX 论文宜显式选择环境。

## 调度与预算

在首次启动模型前核对问题、允许的假设、模型连接与预算。`start` 去掉 `--paused` 或执行 `resume` 会启动后台调度，可能消耗模型额度。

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

运行中可用 `tenon concurrency --run "$id" --max-agents 3 --lean-slots auto` 调整名额，用 `tenon mode --run "$id" --mode fast` 改变后续调度。策略在创建时选择。

预算参数可传给 `start` 或 `budget`。例如 `tenon budget --run "$id" --max-responses 30 --json` 将本轮累计上限改为 30，只变更指定项。调整后若项目处于暂停状态，仍需另行 `resume`。

| 参数 | 计量 |
| --- | --- |
| `--max-turns N` | 自动请求总次数，含重试，默认 60 |
| `--max-responses N` | 成功返回结构化响应的次数 |
| `--max-tokens N` | 本轮累计 Token，已有在途请求仍会结算 |
| `--max-api-cents N` | 按本机价格配置估计的自动 API 请求费用，单位为人民币分 |
| `--min-remaining-percent N` | 任一订阅窗口的剩余百分比达到或低于该值时暂停，范围 1–100 |

任一限制触发即暂停新请求。除 `--max-turns` 外，各项可用 `off` 关闭。程序读取 `budget --json` 的 `turns`、`responses`、`tokens`、`api_cents`、`in_flight`、`hit` 与 `reason`。若 `token_complete=false` 或 `api_incomplete=true`，对应计量缺失，保留未知状态。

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

1. **运行状态**看 `status.state`。`starting/running` 表示后台活动，`pausing/stopping` 表示正在交接，`paused` 查看预算和暂停原因，`waiting` 查看决策，`blocked` 查看阻碍，`failed/interrupted` 检查运行记录。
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
- **分支阻塞**。`resume --run "$id" --plan-task 目标ID` 可单独恢复没有自身阻塞、尚未派工的开放 Manager 分支。对已固定委托、无在途任务、有受阻项且没有待做项的 `paused/blocked` 项目，`resume --run "$id" --recheck` 可单独重验，不接受追加预算或重建会话参数。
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
