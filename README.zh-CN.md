# Tenon

[English](README.md) · [在线回放](https://shealizon.github.io/Tenon-Panel/examples/kakeya/?opening=home&play=1&lang=zh-CN) · [常见问题](#常见问题) · [对比实验](docs/benchmarks/README.zh-CN.md) · [快速配置](#快速配置) · [CLI](docs/CLI.md) · [Agent API](docs/API.md)

**Tenon 是一个多 Agent 协作的 Lean 4 证明框架。** 你可以给它一道题，也可以直接给它一篇论文。Tenon 借助 LLM 提取数学目标，把证明组织成有向无环图（DAG）。每个节点记录要证明的命题、依赖的引理和对应的 Lean 声明。

- **效率优化**　一个 Agent 等待 Lean 核验时，其他 Agent 可以立即使用空出的模型名额。模型请求和 Lean 核验分别调度，Lean 并发还会根据本机负载自动调整。
- **成本控制**　把相关命题放在一起证明，复用已有上下文和提示缓存。你可以给不同角色分配不同的模型，也可以限制请求次数、Token 和 API 费用。达到预算后，Tenon 会暂停发起新请求。
- **系统稳定**　如果某条辅助命题被证伪，Manager 可以调整这条分支的证明路线，保留仍然适用的引理。长时间运行中途出错，也可以从检查点恢复。
- **适应不同规模**　简单命题可以交给一个 Agent 直接证明。处理整篇论文时，多个 Agent 可以同时证明不同分支，共用同一条引理。即使引理还没证完，上层证明也能先把它作为前提进行条件核验。
- **全流程自动，随时可介入**　你只需要提交问题并确认委托。运行中可以补充文献、修改预算，或告诉 Agent 优先证明哪个节点。为此我做了 [Tenon Panel](https://github.com/Shealizon/Tenon-Panel/blob/main/README.zh-CN.md)，你可以边对话边看证明图，点开任一节点查看数学陈述和 Lean 代码。
- **接入自己的智能体**　通过 [CLI](docs/CLI.md) 或 [Python API](docs/API.md)，你可以让常用的智能体创建项目、查看证明关系、取回核验通过的 Lean 源码。

**让智能体安装。** 在 Codex 等能操作本机的智能体中发送下面这句话。

> 请用 [Tenon Skill](https://github.com/Shealizon/Tenon-Skill) 安装 Tenon 并打开本地面板。先用一个小例子检查 Lean，暂不调用模型。

在 Mac 或终端上可以直接[快速配置](#快速配置)。想先看看证明图，可以[打开三维挂谷回放](https://shealizon.github.io/Tenon-Panel/examples/kakeya/?opening=home&play=1&lang=zh-CN)。

## 0.23.1 主要变化

- macOS 上的多个项目共享资源队列。模型请求总上限可设为 1–16，单项目上限仍为 1–8。准备环境时逐项放行，内存或文件资源紧张时限制新请求，恢复后逐步增加名额。
- Codex 在模型请求发出前读取配置遇到内部错误时，可重连一次。准备阶段的错误会按原因分类。
- 文献检索最多返回十个候选，按需读取全文。确认创建时核对所选资料版本，避免把其他候选带入项目。
- 整理项目时可以保存分组次序。报告按已核实的引用组织证明依赖，区分保存记录与当前核验状态。

详见[停滞与等待判定](docs/RuntimeProgress.zh-CN.md)和[工具接口](docs/API.md)。使用桌面界面时请配套安装 0.23.1 面板。

## 性能与资源消耗

下方为早期版本的实测记录。0.23.1 尚未按这套方案复测。

我选了四道不同规模的列表题，每道题跑 6 次。**24 次都在预算内交付，并通过独立 Lean 核验。** 下表给出每次证明的平均消耗，内存取每组测得的最高值。

| 命题规模与内容 | 耗时（秒） | Token | 标准积分¹ | CPU 秒 | 峰值内存（MiB） |
| --- | ---: | ---: | ---: | ---: | ---: |
| 小型 · 反转与拼接 | 13.74 | 9,242 | 1.20 | 4.75 | 1,397.59 |
| 中型 · 带累加器的逆序映射 | 13.82 | 6,582 | 1.11 | 4.61 | 1,365.78 |
| 大型 · 列表分区与守恒 | 21.78 | 7,170 | 1.85 | 4.85 | 1,406.80 |
| 超大型 · 带状态的分段合并 | 48.89 | 27,665 | 3.99 | 19.43 | 1,423.78 |

测试使用 `gpt-6.3-astra`，推理强度为 medium。机器是 10 核 Apple M5、24 GiB 内存，系统为 macOS 27.0，Lean 版本为 4.35.0。Tenon 使用效率模式（`fast`）和自动策略（`auto`），模型与 Lean 的并发上限均为 1。

<details>
<summary>查看每档 6 次的总消耗、积分算法和测试条件</summary>

| 每档 6 次 | 耗时（秒） | Token | 标准积分¹ | CPU 秒 |
| --- | ---: | ---: | ---: | ---: |
| 小型 | 82.41 | 55,453 | 7.21 | 28.50 |
| 中型 | 82.94 | 39,494 | 6.65 | 27.65 |
| 大型 | 130.67 | 43,017 | 11.12 | 29.09 |
| 超大型 | 293.35 | 165,989 | 23.96 | 116.60 |
| **合计 24 次** | **589.37** | **303,953** | **48.94** | **201.84** |

每道题在两组对比实验中各跑 3 次。每次最多 420 秒、24 次模型请求、20 万 Token。耗时包括 Tenon 内部核验，外部独立复核共另用 15.26 秒。CPU 时间和常驻内存（RSS）来自进程树采样。数据取自开发期间的不同版本，机器负载、模型响应和缓存命中情况会影响结果。

¹ 按[标准费率](https://help.openai.com/en/articles/12642688-chatgpt-rate-card-for-plus-pro-and-business)估算，每百万未缓存输入、缓存输入、输出 Token 分别计 200、10、1,000 积分。测试期间同一账号还有其他任务，无法从这些记录单独算出 Pro 20x 的订阅消耗比例。你可以在同一个额度周期内单独运行项目，对比运行前后的[订阅剩余额度](https://help.openai.com/en/articles/11369540-using-codex-with-your-chatgpt-plan)。

[复算方法](docs/benchmarks/README.zh-CN.md#复算与数据口径) · [CPU 与输出记录](docs/benchmarks/resources.csv) · [积分计算](tenon_runtime/report.py#L122-L132)

</details>

**大型证明的实际运行。** [三维挂谷猜想](https://shealizon.github.io/Tenon-Panel/examples/kakeya/?opening=home&play=1&lang=zh-CN)项目累计运行 37 小时 32 分钟，四项管族估计和三个维数结论全部通过 Lean 核验。你可以直接看[一条辅助命题被证伪后，Agent 如何调整路线](https://github.com/Shealizon/Tenon-Panel/blob/main/examples/kakeya/README.zh-CN.md)，或下载[独立 Lean 工程](https://github.com/Shealizon/Kakeya-Lean/blob/main/README.zh-CN.md)。

## 对比实验

### 与 Archon、LeanFlow 同题对比

四道题、三种模型，每个模型在每道题上跑 3 次。两组实验分别重跑 Tenon。**在双方都按预算交付的 45 对结果中，Tenon 每一次都用时更短，消耗的 Token 也更少。**

![Tenon 与 Archon 分别交付 33 和 27 次，Tenon 与 LeanFlow 分别交付 34 和 18 次。耗时和 Token 只比较双方均通过的 27 对和 18 对。](docs/benchmarks/paired.svg)

与 Archon 共同通过的 27 对中，Tenon 累计**少用 44.85% 的时间和 76.37% 的 Token**。与 LeanFlow 共同通过的 18 对中，累计**少用 77.18% 的时间和 93.44% 的 Token**。这里的 Token 包括缓存输入。[查看逐组结果](docs/benchmarks/README.zh-CN.md#同模型配对)

### 大型单定理

20 个参测框架或组件分别证明 Pell 递推和有序列表区间分段，每道题重复 3 次。在 6 次全过的 13 个参测入口中，Tenon **含独立复核的总耗时最短，含缓存的总 Token 消耗最低**。

![Tenon 用 159.21 秒、65,648 Token 完成六次证明。图中列出全部六次通过的 13 个入口。](docs/benchmarks/large.svg)

### 多文件工程

在 8、48、64 个文件的工程上，Tenon **12 次全部交付**，560 个目标和 560 条指定依赖均通过核验。相同预算下，LeanFlow Research 完整交付了 0 次。

另一组实验只改了一条调度规则。中间命题仍然可以提前试证，根命题等直接依赖全部发布后再开始合成。四个工作区之间相互引用的工程，整图通过次数**从 0/12 提升至 12/12**。

[完整报告](docs/benchmarks/README.zh-CN.md) · [473 条逐次记录](docs/benchmarks/results.csv) · [32 个外部项目的接入方式](docs/benchmarks/entries.csv) · [并发实验](docs/benchmarks/slots.csv)

## 快速配置

[下载 Windows 套件、Apple 芯片 Mac 应用或离线安装包](https://github.com/Shealizon/Tenon-Panel/releases/tag/v0.23.1)。升级前请暂停运行、关闭旧面板并备份工作区。保留原版本，以便需要时恢复。

**通过 PyPI 安装。** 在新建并激活的 Python 虚拟环境中运行以下命令。它会同时安装[面板](https://pypi.org/project/tenon-panel/0.23.1/)和[内核](https://pypi.org/project/tenon-lean/0.23.1/)。仅使用命令行时可单独安装 `tenon-lean==0.23.1`。

```sh
python -m pip install "tenon-panel[core]==0.23.1"
tenon-panel
```

运行 `tenon --version` 可核对已安装的内核版本。

首次核验证明需要 Lean 4。请在设置中检查环境。下载缺少的工具链或 Mathlib 需要联网。

**使用面板。** 在搭载 Apple 芯片的 Mac 上，打开桌面包里的 **Tenon.app**。在 macOS 或 Linux 上，也可以用 [uv](https://docs.astral.sh/uv/getting-started/installation/) 启动本地安装包。在解压后的 **0.23.1** 目录运行以下命令。

```sh
uvx --offline --no-index --find-links ./wheels tenon-panel@0.23.1
```

在浏览器里检查 Lean 环境、选择模型并保存新项目的运行偏好。长期使用可参考[面板的 uv 与 Homebrew 安装说明](https://github.com/Shealizon/Tenon-Panel/blob/main/README.zh-CN.md#安装)。在同一环境装好核心与面板后，运行 `tenon` 就能打开工作区。`tenon desktop --status` 可以找回面板地址。

**Windows 10/11 x64。** 使用 Python 3.12 或更新版本。桌面包解压后双击 `Start.cmd`，用 `Check.cmd` 做独立检查。仅使用核心时，在 PowerShell 中运行 `py -3 -m pip install tenon-lean==0.23.1`，然后执行 `tenon project list --json`。安装 Lean 工具链后可核验证明。Mathlib 还需要 Git。Windows 凭据管理器和临时密钥均由[核心管理](docs/Credentials.md)。

**只使用核心。** 后面的示例需要源码仓库里的脚本。在 macOS 或 Linux 上准备 Git、Python 3.9 及以上版本和 [Elan](https://github.com/leanprover/elan)。运行以下命令，保持这个终端的虚拟环境处于激活状态。

```sh
git clone https://github.com/Shealizon/Tenon.git
cd Tenon
python3 -m venv .venv
. .venv/bin/activate
python -m pip install .
elan toolchain install leanprover/lean4:v4.35.0
tenon --help
```

### 无面板工作区

只安装核心即可运行 `tenon pilot`，用 `tenon project` 创建和控制委托，用 `tenon reference` 管理文献，用 `tenon preset` 管理并核验预设。证明图、Lean 源码和交付报告分别通过 `graph`、`library`、`export` 读取。后台任务由 Tenon 执行，关闭面板后仍可从同一数据目录接手。详见[工作区命令](docs/CLI.md#独立工作区)与 [Python Workspace](docs/API.md#本机工作区与角色会话)。

## 尝试运行示例

先在 `Tenon` 目录运行[加法示例](examples/compose.sh)。脚本会自动创建文件，在本机核验两条证明，全程不调用模型。

```sh
bash examples/compose.sh
```

输出第一行「工作目录」后面是示例所在的文件夹。打开其中的 `plan.json`，可以看到要证明的结论和它依赖的引理。再打开同一目录下的 `Demo/Demo.lean`。第一条证明交换两个加数，第二条对等式两边同时加 1。

```lean
theorem Demo.swap (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem Demo.result (a b : Nat) : (a + b) + 1 = (b + a) + 1 :=
  congrArg Nat.succ (Demo.swap a b)
```

终端末尾出现 `完整核验通过 2/2 项` 和 `result · 完成` 时，两条证明都已通过。Tenon 同时检查了 `Demo.result` 确实调用了 `Demo.swap`。

## 尝试自动证明

这一次只给题目，让 Agent 自己写证明。用 `tenon connection login codex` 为当前 Tenon 工作区独立登录 Codex。也可以通过 `tenon connection` 或在[交互面板](https://github.com/Shealizon/Tenon-Panel/blob/main/README.zh-CN.md#配置模型)里设置默认 API 连接。

**第一步，保存题目。** 在 `Tenon` 目录新建 `problem.txt`，写入下面这句话并保存。

```text
证明对任意自然数 a、b，都有 (a + b) + 1 = (b + a) + 1。
```

**第二步，创建项目。** 在刚才的终端运行下面这段命令。它会读取题目，将模型请求上限设为 20 次，把运行 ID 存到 `$id`。看到 `state` 为 `paused` 时，项目就准备好了。

```sh
run=$(tenon start --problem "$(cat problem.txt)" --system-env basic \
  --max-turns 20 --paused --json) &&
id=$(printf '%s\n' "$run" | python -c 'import json, sys; print(json.load(sys.stdin)["id"])') &&
tenon status --run "$id" --json
```

**第三步，开始证明。** 先运行 `tenon doctor` 检查配置。确认可以使用模型额度后，再运行下面的命令，等待本轮完成或暂停。

```sh
tenon resume --run "$id" --wait
tenon delivery show --run "$id" --json
```

**第四步，查看结果。** 交付记录中出现 `"accepted": true` 就表示整体验收通过。如果运行暂停，用 `tenon status --run "$id"` 查看原因。重新打开终端后，可以用 `tenon list` 找回运行 ID。

在 [Tenon Panel 0.23.1](https://github.com/Shealizon/Tenon-Panel/blob/main/README.zh-CN.md#核对交付结果) 中打开「交付 → 公理审计」，可查看每项结果传递依赖的公理，导出 JSON 报告。Owner 是否生成交付说明不影响 Lean 核验结果。

| 你想做的事 | 命令 |
| --- | --- |
| 用仓库里的 TeX 论文创建项目 | `tenon start --paper cases/logic.tex --system-env basic --paused` |
| 核对需要交付的结论 | `tenon scope show --run "$id"` |
| 查看耗时、用量和任务交接 | `tenon review --run "$id"` |
| 核对各次请求用量、工具回执和输入稿号 | `tenon review --responses --run "$id" --json` |
| 在当前步骤完成后暂停 | `tenon pause --run "$id" --after-step --wait` |
| 保存检查点 | `tenon checkpoint --run "$id"` |
| 从检查点恢复为新项目 | `tenon restore --run "$id"` |

如果你已经有 Lake 工程，把 `--system-env basic` 换成 `--environment 工程路径`，Tenon 会单独准备一份副本。你可以用 `TENON_HOME` 或 `--home` 指定项目数据目录。

## 常见问题

### Q: 为什么要形式化？

A：首先最重要的作用就是正确性检验。Lean 的数学形式化相当于把数学的严格证明过程转化为具体的计算机代码，只要编译通过，就表示定理完全正确无误。对于一些数学论文，即使是顶刊，也有可能会有小错误、笔误以及省略的条件，但形式化要想成立，这些小错误和省略都必须完全修正至少才能通过。如果你是审稿人，尝试用该系统证明一下正确性也未尝不可（不过就目前的数学论文泛 AI 化的趋势来看，文笔和叙述逻辑也同等重要）。

形式化可以帮你自动扩大一些条件的适用范围。比较简单的例子就是，如果你的论文原定理某个空间条件是实数空间，检查了一遍证明过程发现实数完全可以扩大到复数，甚至任何普通的域空间，那或许也会发现一些更加本质的结论。

对于我们的形式化系统来说，你还可以直观查看依赖关系。比如，你可以知道这个定理事实上依赖哪些引理，当你想要查找或者更改时，这通常是理清逻辑的一个很不错的工具。如果你想学习一门数学课程或者一篇数学论文，通过依赖关系，结合我们的面板，在对话助手的指引下会让你学的更加透彻。

### Q：为什么不直接询问同模型的 AI 处理？

A：原因很简单：更快、通过率更高、更省 Token。我们项目初期就是打算至少超过单智能体（允许创建子智能体）的表现，后来发现已经远远超过了单智能体，并在各项实验中超过了各种类似的其他智能体架构。除此之外系统还可以帮助证明节点的 DAG 可视化，以及项目管理与复用机制可以尽可能减少冗余的计算与消耗。

### Q：这个系统目前能做到什么规模？

A：我用 Tenon 完成了三维挂谷猜想的形式化。当时主要参考的是 Guth、Wang 和 Zahl 的[简化证明](https://arxiv.org/abs/2601.14411v2)，全文 49 页，可以在这里看看[整个过程](https://shealizon.github.io/Tenon-Panel/examples/kakeya/?opening=home&play=1&lang=zh-CN)。文中有几项关键的估计来自 Wang 和 Zahl 早先的两篇论文，为了完整证明也同样形式化了其中的一些结论。可以参考相关数据：共用时 37 小时 32 分钟（不计中途暂停的时间），四项管族估计和三个维数结论都通过了 Lean 核验，整理后的 [Lean 主库和补充库](https://github.com/Shealizon/Kakeya-Lean/tree/0a7ddbf37d0f396c23ef3a04b94c9d6b361b4fb7)合计 176,302 行。

### Q：能用它做原创性的数学研究吗？

A：我觉得目前有这个潜力。有时候一篇文章写到一半，觉得只要能得到某个估计，主定理应该就能证出来了。实际上这里有两个问题，一个是这个估计能不能证出来，另一个是为了得到主定理这个估计究竟需要做到什么程度。在 Tenon 里，一部分智能体可以去证明这个估计，另一部分暂且假设它成立接着往下做。比如前面的估计里有一个 $\log N$ 一直去不掉，后面恰好有个 $N^{-\delta}$（$\delta>0$）可以把它吸收掉，那么原来手头的估计也就够用了。

即使一时还证不出主定理，能把原来的问题严格地归结到一两条具体的引理上本身也是一个进展。毕竟草稿上写一句“只需证明如下引理”，有时候光是把这个“只需”交代清楚就得写上十几页纸。

### Q：每一次都要证明到最基础的命题吗？

A：如果是第一次完整证明，那确实是这样，证明会用到大量的基础命题，这也是 Lean 的严谨性所要求的，否则默认一个错误的小定理就可能推出一个完全错误的结论。证明所需要的深度和领域现有的数学库有很大关系，比如 Mathlib 里已经有的定理，直接引用就可以了；但大部分领域目前 Lean 仍然存在空白，即使一个简单的定理都需要大篇幅的基础知识铺垫。

不过，我们的系统支持将你的成果整理成预设，以后遇到同领域的问题可以直接使用而无需重新写 Lean 证明。比如上面挂谷项目中的[管族体积下界估计](https://github.com/Shealizon/Kakeya-Lean/blob/0a7ddbf37d0f396c23ef3a04b94c9d6b361b4fb7/KakeyaTest.lean#L27-L36)，在别的问题中也可以单独调用。长期做同一个方向会不断积累很多相关内容，后续证明也会不断简化。预设就相当于一个不断沉淀积累的领域价值资产，会随着不断更新越来越好用。

当然有时候我只想理清一篇文章中几个主要结论之间的依赖关系。理论上也可以跟系统说先把其中几条简单的定理当作已知条件，只检查后面的结论能否由它们推出。不过对于这种用法，目前还没有一套严格的规范，未来可能会在系统提供支持。

## 基本架构与 Agent 接口

Owner 整理要证明的结论，Manager 拆分目标和选择证明路线，Prover 提交 Lean 证明，Doctor 诊断受阻的分支。调度器根据依赖图决定哪些任务可以并行，核验器根据同一张图检查证明是否实际调用了所需的声明。

| 模块 | 主要功能 |
| --- | --- |
| [证明计划](tenon/plan.py) | 记录命题、共享依赖和合成方法 |
| [调度器](tenon_runtime/runtime.py)与[会话](tenon_runtime/session.py) | 派发任务，检查角色权限，分配模型与 Lean 并发名额 |
| [证明工程](tenon_runtime/proof.py) | 在 Lake 工程里管理草稿、核验候选证明和测试下游调用 |
| [内核核验](tenon/kernel_gate.py)与 [Lean 探针](tenon/Probe.lean) | 核对声明、传递公理依赖和证明体中的引用 |
| [运行记录](tenon_runtime/state.py)与[交付](tenon_runtime/workspace.py) | 用 SQLite 保存事件，导出已核验的源码 |

使用命令行时可以查阅 [CLI 手册](docs/CLI.md)。接入自己的智能体时，[Agent API](docs/API.md) 提供了 `tenon call` 和 Python `Session` 示例。以下命令分别列出全部工具、当前角色可用的工具和交付结果。

```sh
tenon tools --all --json
tenon tools --run "$id" --json
tenon delivery show --run "$id" --json
```

<details>
<summary>构建与测试 Python 包</summary>

```sh
python -m pip install build ruff
python -m build
ruff check .
ruff format --check .
python -m unittest discover -s tests
```

[pyproject.toml](pyproject.toml) 定义命令行入口和随包分发的 Lean 文件。[MANIFEST.in](MANIFEST.in) 将示例、测试和实验数据加入源码包。核心运行时使用 Python 标准库。提取 PDF 文字时，macOS 使用 PDFKit，Linux 和 Windows 使用 `pdftotext`。

macOS 上的 API 连接使用独立的钥匙串程序。桌面包已经内置，单独安装核心时首次使用会通过 Xcode 命令行工具编译。详见[钥匙串授权](docs/CLI.md#macos-钥匙串)。

</details>

[Apache License 2.0](LICENSE) · [Tenon 仓库合集](https://github.com/stars/Shealizon/lists/tenon)
