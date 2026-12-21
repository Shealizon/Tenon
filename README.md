# Tenon

Tenon 是面向 Lean 4 的证明规划与核验工具。它把数学问题拆成有依赖关系的目标，将每个目标绑定到 Lean 声明，记录证明、实际引用和核验结果。你可以在终端逐步推进，也可以交给多个智能体并行处理。

## 从目标到证明

假设要证明 `(a + b) + 1 = (b + a) + 1`。先把 `a + b = b + a` 登记为引理。引理通过核验后，`tenon plan next` 给出父目标、合成方法和可调用的声明。父证明用 `congrArg Nat.succ` 引用该引理，`tenon verify` 检查两个声明及其依赖，`tenon plan check` 判断根目标是否完成。

这个过程也适用于多文件工程和整篇 TeX 原稿。

- **共享引理**可以被多条分支引用。更新上游证明后，Tenon 根据文件和声明记录找出需要重新核验的部分。
- **并行试证**让不同任务各自保留上下文、草稿和修订号。模型调用与 Lean 核验有独立的并发上限，运行中可以分别调整。
- **逐项验收**把原始结论、声明和实际证明对应起来。核验检查声明的传递公理依赖、证明体中的实际引用和下游调用。原文与形式化陈述的对应关系可用 `attest` 单独登记。
- **中断恢复**保留任务、事件和已核验成果。可以暂停后续跑，也可以从检查点恢复出一份新的运行。

## 安装与示例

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

## 交给智能体

新问题或 TeX 原稿由 Owner 整理交付清单，Manager 拆分目标并派工，Prover 提交候选证明。运行时把候选写入独立工程，再交给 Lean 核验。自动运行使用已登录的 Codex CLI，或在 [Tenon Panel](https://github.com/Shealizon/Tenon-Panel) 中配置的 API 连接。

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

## 架构

| 层 | 入口 | 职责 |
| --- | --- | --- |
| 目标计划 | [plan.py](tenon/plan.py) | 维护依赖图、拆分依据、目标绑定和下一步动作 |
| Lean 核验 | [kernel_gate.py](tenon/kernel_gate.py)、[Probe.lean](tenon/Probe.lean) | 编译声明，提取公理与证明依赖，对照登记的调用关系 |
| 证明工程 | [proof.py](tenon_runtime/proof.py)、[lean.py](tenon_runtime/lean.py) | 准备 Lake 工程，管理草稿、候选版本和下游试检 |
| 任务调度 | [runtime.py](tenon_runtime/runtime.py)、[session.py](tenon_runtime/session.py) | 分配角色与任务，执行工具调用，管理并发和预算 |
| 状态与交付 | [state.py](tenon_runtime/state.py)、[workspace.py](tenon_runtime/workspace.py) | 保存 SQLite 日志，提供运行快照、项目操作与已验收源码 |

`tenon` 是统一命令行入口。Python 客户端可用 `tenon_runtime.Session` 调用角色工具，`tenon tools --all` 列出工具、必填参数和可用角色。安装面板后，`tenon monitor` 通过 `tenon.commands` 入口加载本机网页服务。

## 构建与测试

```sh
python -m pip install build ruff
python -m build
ruff check .
ruff format --check .
python -m unittest discover -s tests
```

[pyproject.toml](pyproject.toml) 定义命令行和安装包。wheel 包含 `tenon`、`tenon_runtime`、`Probe.lean` 和 `ProofUse.lean.inc`，运行时使用 Python 标准库。[MANIFEST.in](MANIFEST.in) 将示例、脚本与测试加入源码包。构建产物位于 `dist/`。

完整测试使用 Git、Lean 4.35.0 和 Lake。Linux 上的 PDF 文本提取使用 Poppler 的 `pdftotext`，macOS 使用 PDFKit。测试中的模型响应由本地测试程序提供。
