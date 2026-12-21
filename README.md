# Tenon

**Tenon 是一个多 Agent 协作的 Lean 4 证明框架。** 它把从单条定理到整篇论文的证明组织成有向无环图（DAG）。多个 Agent 沿不同分支并行工作，共享已证引理。调度器分别安排模型请求和 Lean 核验，根据依赖、负载和预算决定下一步。

[仓库合集](https://github.com/stars/Shealizon/lists/tenon) · [安装向导](https://github.com/Shealizon/Tenon-Skill) · [交互面板](https://github.com/Shealizon/Tenon-Panel) · [对比实验](docs/benchmarks/) · [CLI](docs/CLI.md) · [Agent API](docs/API.md)

## 从一个问题开始

把下面这句话发给能在本机执行命令的 Codex 或其他智能体。

> 请从 https://github.com/Shealizon/Tenon-Skill 安装 `skills/tenon`，检查本机环境，运行一个不调用模型的 Lean 示例。等我需要查看证明图时再装面板。

也可以直接提供题目、TeX 原稿或已有 Lake 工程。希望自己操作时，跳到[本地示例](#运行本地示例)或[自动证明](#自动证明)。

## 一张图如何协调多名证明者

假设论文中的两个结论都用到了同一个估计。Tenon 只需登记一个估计节点。负责两条分支的 Agent 能分别起草证明，负责估计的 Agent 可以独立试证。节点保留数学陈述、Lean 声明、依赖、合成方法和核验状态。

```mermaid
flowchart TD
    A["结论 A"] --> C["引理 A₁"]
    A --> S["共享估计"]
    B["结论 B"] --> S
    B --> D["引理 B₁"]
    S --> E["局部估计"]
    S --> F["尺度变换"]
```

箭头从结论指向所需的前提。点开「共享估计」可以追到两个直接依赖，反向查看可以找到同时受它影响的结论 A 和 B。[Tenon Panel](https://github.com/Shealizon/Tenon-Panel) 支持沿这两个方向展开任意层级。

1. **分解与派工。** Owner 整理原始委托，Manager 为各目标选择路线和子目标，Prover 在独立上下文中提交候选。每个分支保留草稿、修订号和调用方。
2. **条件核验与合成。** 子命题接口固定后，父证明可以先按这些前提试检。前提闭合后，Tenon 合并相关结果送交正式核验，检查传递公理依赖、证明体中的实际引用和真实下游调用。
3. **受阻与改线。** Doctor 根据失败记录给出诊断。若辅助命题被反驳，Manager 可以更换依赖，保留仍适用的引理。更新上游声明后，系统定位需要复验的下游证明。
4. **恢复与交付。** 运行日志记录派工、核验、交接与改线。可以暂停续跑、从检查点恢复到独立工程，最后按原始委托逐项核对证明和反驳。

## 如何把资源用在证明上

| 场景 | Tenon 的调度方式 |
| --- | --- |
| 一条定理或小组声明 | 自动策略优先尝试整组直证，减少拆分和上下文重复 |
| 多条分支共享前提 | 将关联目标分组。等待依赖、执行工具或等待 Lean 的任务释放模型名额，其他已就绪任务可以补位 |
| 多文件、跨工作区工程 | 中间证明可提前试检。对于符合条件的预设根目标，等直接前提发布后再派发合成任务，减少接口变化引发的返工 |
| 本机资源有限 | 模型调用与 Lean 试检、正式核验分开限流。Lean 可随负载调整并发，用户也可以在运行中手动调整两项上限 |
| 长时间自动运行 | 默认经济模式，效率模式更早并行拆组。可以按角色选择模型，限制累计 Token、响应轮数与自动请求次数，通过 `review` 定位等待和用量来源 |

## 对比实验

[实验报告与逐次数据](docs/benchmarks/)收录 473 条试验记录和 8 次并发试验。各组分别比较交付率、耗时、模型请求和 Token 用量。中型单题组覆盖 33 个入口，包括完整控制器、证明循环、单节点流程和组件测试。[接入清单](docs/benchmarks/entries.csv)列出具体测试范围和上游版本。

| 实验 | Tenon | 对照与观察 |
| --- | --- | --- |
| [列表题与 Archon](docs/benchmarks/#同模型配对) | 预算内交付 33/36 | Archon 27/36。双方都交付的 27 对中，Tenon 累计框架用时少 44.85%，含缓存 Token 少 76.37% |
| [列表题与 LeanFlow](docs/benchmarks/#同模型配对) | 预算内交付 34/36 | LeanFlow 18/36。双方都交付的 18 对中，Tenon 累计框架用时少 77.18%，含缓存 Token 少 93.44% |
| [大型单定理](docs/benchmarks/#中型与大型单定理) | 6/6，累计 159.21 秒、65,648 Token | 20 个入口中 13 个六次全过。Tenon 在全过组中含复核的总时间与含缓存 Token 最少。扣除缓存读取后 LeanMarathon 用量更低 |
| [8、48、64 文件工程](docs/benchmarks/#多文件并发) | 12/12，核对 560 个节点和 560 条指定依赖 | LeanFlow Research 在相同预算内完整交付 0/12 |
| [96、128 文件工程](docs/benchmarks/#多文件并发) | 6/6，累计 1,108.63 秒 | 三套配置均全过。AutoLean 加外部分层调度用时 679.70 秒，Archon 并行证明阶段用时 717.20 秒 |

**调度本身会影响验收结果。** 在 64、96 节点的跨工作区试验中，延后预设根目标的合成后，整图通过数由 0/12 提升至 12/12。在另一组四节点共享引理试验中，逐项证明每轮调用四次模型，平均耗时 30.77 秒。按关联分组后每轮调用一次，平均耗时 13.10 秒。详见[策略与并发试验](docs/benchmarks/#调度策略)。

两组列表题分别运行 Tenon，均为三种模型、四道题、每题三轮。各组计时、缓存和预算口径见[统计说明](docs/benchmarks/#复算与数据口径)。在仓库根目录运行 `python3 docs/benchmarks/summarize.py` 可离线复算表格。

## 数学项目

**三维挂谷猜想。** 这次运行从选定论文、确认委托开始，经管族估计与覆盖论证，最终核验七项结论。可以[从第一次提问开始回放](https://shealizon.github.io/Tenon-Panel/examples/kakeya/?opening=home&play=1)，或直接查看[辅助命题被反驳后如何调整路线](https://github.com/Shealizon/Tenon-Panel/tree/main/examples/kakeya)。[Kakeya-Lean](https://github.com/Shealizon/Kakeya-Lean) 是可独立构建的 Lean 工程，提供完整证明、调用示例和公理检查。

## 运行本地示例

要证明 `(a + b) + 1 = (b + a) + 1`，先把 `a + b = b + a` 登记为子目标，在计划的 `via` 字段写下合成方法。子目标通过后，`tenon plan next` 会回到父目标，列出可用的声明。

```lean
theorem Demo.swap (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem Demo.result (a b : Nat) : (a + b) + 1 = (b + a) + 1 :=
  congrArg Nat.succ (Demo.swap a b)
```

`tenon verify` 检查证明体中对 `Demo.swap` 的引用和传递公理依赖。`tenon plan check` 沿依赖图检查根目标是否完成。这个例子只用 Lean 自带的定理。

在 macOS 或 Linux 上使用 Python 3.9 及以上版本。管理计划只需 Python。编译和核验需要 Lean 与 Lake，示例使用 Elan 管理的 Lean 4.35.0。

```sh
git clone https://github.com/Shealizon/Tenon.git
cd Tenon
python3 -m venv .venv
. .venv/bin/activate
python -m pip install .
tenon --help
```

安装好 [Elan](https://github.com/leanprover/elan) 后，运行上面的[加法示例](examples/compose.sh)。脚本在临时目录创建 Lake 工程，使用 Lean 自带的 `Nat.add_comm`，全程在本机执行。末尾应显示 `完整核验通过 2/2 项` 和 `result · 完成`。

```sh
elan toolchain install leanprover/lean4:v4.35.0
bash examples/compose.sh
```

## 自动证明

自动运行使用已登录的 Codex CLI，或在 [Tenon Panel](https://github.com/Shealizon/Tenon-Panel) 中配置的 API 连接。

先用 `--paused` 创建工程。下面的命令会保存运行 ID，便于在同一终端继续操作。

```sh
id=$(tenon start --problem '证明任意自然数 n 满足 n + 0 = n。' \
  --system-env basic --owner llm --max-agents 3 --paused --json |
  python -c 'import json, sys; print(json.load(sys.stdin)["id"])')
tenon status --run "$id"
```

确认模型连接后，`resume` 开始后台运行。用 `--max-responses` 限制模型响应轮数。

```sh
tenon doctor
tenon budget --run "$id" --max-responses 20
tenon resume --run "$id"
tenon logs --run "$id" --follow
tenon delivery show --run "$id"
```

`delivery show` 按原始清单列出已证明、已反驳、受阻和待处理的结论。JSON 中的 `all_answered` 表示每项都有证明或反驳，`accepted` 表示所选原目标整体验收通过。

| 任务 | 命令 |
| --- | --- |
| 从 TeX 示例开始 | `tenon start --paper cases/logic.tex --system-env basic --paused` |
| 查看运行及当前目标 | `tenon list` |
| 查看交付范围 | `tenon scope show --run "$id"` |
| 暂停并保留进度 | `tenon pause --run "$id" --after-step --wait` |
| 查看耗时、用量和交接 | `tenon review --run "$id"` |
| 保存检查点 | `tenon checkpoint --run "$id"` |
| 从检查点恢复为新运行 | `tenon restore --run "$id"` |

`--environment` 可以指定已有 Lake 工程。每次 `start` 都会准备独立副本。运行目录由 `--home` 或 `TENON_HOME` 指定，默认位于 `${XDG_STATE_HOME:-~/.local/state}/tenon`。

## 面向智能体的接口

[CLI 手册](docs/CLI.md)涵盖输入、环境、调度、预算、JSON 输出、退出码与恢复。[Agent API](docs/API.md)提供 `tenon call` 与 Python `Session` 的完整调用示例，包括无需模型的 Lean 交付、角色授权、工具参数、草稿冲突与增量事件读取。

```sh
tenon tools --all --json
tenon tools --run "$id" --json
tenon delivery show --run "$id" --json
```

第一条命令返回当前版本的工具目录。第二条按运行和身份过滤可用工具。客户端可读取 `parameters`、`required`、`requires_task` 和 `writes` 构造调用。

## 架构

命令行和 Python 会话共用证明计划与核验逻辑。自动运行由调度器分配任务，候选证明写入独立的 Lake 工程。核验结果写回计划，供下一轮派工和最终交付使用。

| 层 | 入口 | 职责 |
| --- | --- | --- |
| 目标计划 | [plan.py](tenon/plan.py) | 维护依赖图、拆分依据、目标绑定和下一步动作 |
| Lean 核验 | [kernel_gate.py](tenon/kernel_gate.py)、[Probe.lean](tenon/Probe.lean) | 编译声明，提取公理与证明依赖，对照登记的调用关系 |
| 证明工程 | [proof.py](tenon_runtime/proof.py)、[lean.py](tenon_runtime/lean.py) | 准备 Lake 工程，管理草稿、候选版本和下游试检 |
| 任务调度 | [runtime.py](tenon_runtime/runtime.py)、[session.py](tenon_runtime/session.py) | 分配角色与任务，执行工具调用，管理并发和预算 |
| 状态与交付 | [state.py](tenon_runtime/state.py)、[workspace.py](tenon_runtime/workspace.py) | 保存 SQLite 日志，提供运行快照、项目操作与已验收源码 |

`tenon` 是统一命令行入口。安装面板后，`tenon monitor` 通过 `tenon.commands` 入口加载本机网页服务。

## 构建与测试

```sh
python -m pip install build ruff
python -m build
ruff check .
ruff format --check .
python -m unittest discover -s tests
```

[pyproject.toml](pyproject.toml) 定义命令行和安装包。wheel 包含 `tenon`、`tenon_runtime`、`Probe.lean` 和 `ProofUse.lean.inc`，运行时使用 Python 标准库。[MANIFEST.in](MANIFEST.in) 将示例、脚本、测试、接口手册和实验数据加入源码包。构建产物位于 `dist/`。

完整测试使用 Git、Lean 4.35.0 和 Lake。Linux 上的 PDF 文本提取使用 Poppler 的 `pdftotext`，macOS 使用 PDFKit。测试中的模型响应由本地测试程序提供。

## 许可证

[Apache License 2.0](LICENSE)
