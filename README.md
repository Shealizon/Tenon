# Tenon

**Tenon 把数学问题或 TeX 论文拆成可由 Lean 4 逐项核验的证明工程。** 从最终结论出发，记录每一步需要哪些引理、如何合成父证明，再检查 Lean 声明实际引用了哪些结果。你可以在终端手动推进，也可以让多个智能体并行试证。

[运行本地示例](#运行本地示例) · [自动证明](#自动证明) · [架构](#架构) · [图形面板](https://github.com/Shealizon/Tenon-Panel)

## 一条引理如何支撑最终结论

要证明 `(a + b) + 1 = (b + a) + 1`，先把 `a + b = b + a` 登记为子目标，在计划的 `via` 字段写下合成方法。子目标通过后，`tenon plan next` 会回到父目标，列出可用的声明。

```lean
theorem Demo.swap (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem Demo.result (a b : Nat) : (a + b) + 1 = (b + a) + 1 :=
  congrArg Nat.succ (Demo.swap a b)
```

`tenon verify` 检查证明体中对 `Demo.swap` 的引用和传递公理依赖。`tenon plan check` 沿依赖图检查根目标是否完成。这个例子只用 Lean 自带的定理。

## 大型证明如何推进

- **共享引理只需证明一次。** 多个目标可以引用同一条声明。上游文件或声明变化后，核验记录帮助定位受影响的下游证明。
- **分支可以并行试证。** 各任务独立保存上下文、草稿和修订号。模型请求和 Lean 核验分别排队，可以按可用资源调整两者的并发上限。
- **辅助命题被反驳后可以换路。** `task.refute` 提交反驳，`plan.replan` 修改父目标的证明路线。仍然适用的子目标可继续复用，事件记录保留改动前后的依赖关系。
- **区分条件核验和完整证明。** 在前提尚未全部证明时，先检验合成步骤。交付时沿原始清单逐项核对声明、实际引用和下游调用。用 `attest` 单独登记形式化陈述与原文的对应关系。
- **长任务可以暂停、续跑和分叉。** 暂停后继续同一运行，或从检查点恢复到独立副本，比较两条证明路线。

## 运行本地示例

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

新问题或 TeX 原稿由 Owner 整理交付清单，Manager 拆分目标并派工，Prover 提交候选证明，Doctor 根据受阻记录诊断问题。运行时把候选写入独立工程，再交给 Lean 核验。自动运行使用已登录的 Codex CLI，或在 [Tenon Panel](https://github.com/Shealizon/Tenon-Panel) 中配置的 API 连接。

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

命令行和 Python 会话共用证明计划与核验逻辑。自动运行由调度器分配任务，候选证明写入独立的 Lake 工程。核验结果写回计划，供下一轮派工和最终交付使用。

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

## 许可证

[Apache License 2.0](LICENSE)
