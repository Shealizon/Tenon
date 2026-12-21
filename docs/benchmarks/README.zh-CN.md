# Tenon 证明效率与调度实验

[English](README.md)

[473 次运行记录](results.csv) · [32 个外部项目的版本与接入方式](entries.csv) · [CPU 时间与输出 Token](resources.csv) · [8 次并发试验](slots.csv) · [复算与数据口径](#复算与数据口径)

**在双方都按预算交付的 45 对单定理试验中，Tenon 每一次都用时更短，消耗的 Token 更少。** 在共用引理的跨工作区工程中，等根目标的直接前提发布后再派工，整图通过数从 0/12 提升到 12/12。

想估计证明一道题要花多少时间和 Token，可以先看[同模型配对](#同模型配对)。如果多条证明共用引理，可以看[每批安排多少个目标](#多文件并发)，以及[什么时候开始合成根证明](#调度策略)。每次运行都使用新工作区，固定命题和假设。多文件工程还指定了每条证明必须引用哪些引理。

## 同模型配对

Tenon 分别与 Archon、LeanFlow 各跑一组。每组用 4 道列表题、3 个模型，每种组合重复 3 次。同一道题、同一个模型、同一个重复编号构成一对。GPT-6.3 Astra 和 GPT-6.2 Sol 使用 medium 推理档，Kimi K3.1 Pro 使用 high 档。

| 对照 | 预算内交付，Tenon / 对照 | 独立核验通过，Tenon / 对照 | 双方均在预算内交付 |
| --- | ---: | ---: | ---: |
| [Archon 0.3.3](https://github.com/frenzymath/Archon/tree/3fe2618870808d8c20912ab8b5aff80af275a1de) | 33/36 · 27/36 | 34/36 · 27/36 | 27 对 |
| [LeanFlow 0.3.0](https://github.com/epfl-lara/LeanFlow/tree/9a2b6b47ac0b54c2478088a4f6bfb44130f1d650) | 34/36 · 18/36 | 35/36 · 30/36 | 18 对 |

交付率计入全部尝试。[耗时与 Token 对比](paired.svg)只取双方均在预算内交付的配对。框架用时含内部核验，独立复核另计。

| 配对组 | 入口 | 框架用时（秒） | 模型调用 | 含缓存 Token | 扣除缓存读取 | 峰值 RSS（MiB） |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 27 对 | Tenon | 602.99 | 37 | 251,733 | 150,132 | 1,436.88 |
| | Archon | 1,093.35 | 83 | 1,065,438 | 871,134 | 529.94 |
| 18 对 | Tenon | 358.68 | 24 | 148,436 | 102,290 | 1,423.78 |
| | LeanFlow | 1,571.43 | 175 | 2,263,026 | 281,022 | 4,882.05 |

- **Archon 组**的 27 对中，Tenon 累计用时少 44.85%，含缓存 Token 少 76.37%，峰值 RSS 为 Archon 的 2.71 倍。Tenon 由一名证明者直接试证给定命题。Archon 先做规划，最多尝试三次证明，最后复核。
- **LeanFlow 组**的 18 对中，Tenon 累计用时少 77.18%，含缓存 Token 少 93.44%，扣除缓存读取后少 63.60%。LeanFlow 使用 Standard 模式和一名证明者。使用 Sol 时，双方各有 12 份证明通过独立核验，LeanFlow 有 11 份超过含缓存 Token 上限。
- **正确但超出预算的证明**仍保留独立通过记录。Archon 组中，Tenon 有一次用 Kimi 完成分段合并证明，共消耗 204,693 Token，超出上限 4,693。此次计入预算失败。

### 证明一道题要花多少资源？

[首页的资源表](../../README.zh-CN.md)汇总了两组对照中 Tenon 使用 GPT-6.3 Astra 的全部 24 次运行。四道列表题由本项目编写，只用 Lean 自带的 `Init` 库。前三道沿用三题试跑的题面，第四道来自扩展复测。每档一道题，每组各跑三次。题号与 [results.csv](results.csv) 对应。

| 规模与题号 | Lean 定理 | 要证明什么 |
| --- | --- | --- |
| 小型 · `small` | `rev_join` | 两个列表拼接后再反转，等于把两个列表各自反转后按相反顺序拼接。 |
| 中型 · `medium` | `rev_acc` | 从给定初值做左折叠，结果等于先映射、再反转、最后拼接初始列表。 |
| 大型 · `large` | `rev_partition` | 确定分区后得到的两个列表，并证明总长度、逐值计数和成员关系保持不变。 |
| 超大型 · `xl` | `route_chunks` | 合并两段带布尔状态的运算，证明最终状态、两条输出、奇偶性、长度、计数和成员关系。 |

Tenon 采用 `fast` 模式和 `auto` 策略，模型与 Lean 的并发上限各为 1。24 次全部通过，累计用时 589.37 秒，消耗 303,953 Token。小题的 Token 用量比中题高。小题有两轮调用了两次模型，中题每轮只调用一次。每档总量与单次均值可用[文末脚本](#复算与数据口径)复算。

## 中型与大型单定理

中型组统一使用 GPT-6.3 Astra medium。列表折叠、指数下界和唯一原像各跑一轮。**99 次运行通过 94 次，28 个入口三题全过。** 共测试 33 个入口，包括 2 个控制器、11 个证明循环、14 个单节点流程和 6 项组件诊断。组件诊断只测试指定部件。

排除组件诊断后，23 个入口通过了中型组全部三题。我们选取累计用时不超过这 23 个入口中位数两倍的 20 个，进入大型组。每个入口对 Pell 递推和有序列表区间分段各做三轮。

**大型组 120 次运行通过 106 次。** 在[六次全部通过的 13 个入口](large.svg)中，Tenon 的累计用时和含缓存 Token 均最低，分别为 **159.21 秒和 65,648 Token**。扣除缓存读取后，LeanMarathon 为 41,444 Token，低于 Tenon 的 45,887。

<details>
<summary>展开 33 个入口的逐组结果和上游版本</summary>

累计用时包括该入口在本组全部尝试的框架用时和首次独立复核。失败可能提前退出，比较速度时可选取双方共同通过的题目。大型组有 4 次在接收模型响应时出错。未参加大型组或用量记录不全的项目以横线标记。

| 入口 | 接入范围 | 中型通过 | 中型秒数 | 中型 Token | 大型通过 | 大型秒数 | 大型 Token |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Tenon](../../README.zh-CN.md) | 控制器 | 3/3 | 37.33 | 19,919 | 6/6 | 159.21 | 65,648 |
| [EPFL LeanFlow](https://github.com/epfl-lara/LeanFlow/tree/9a2b6b47ac0b54c2478088a4f6bfb44130f1d650) | 控制器 | 3/3 | 163.36 | 399,663 | — | — | — |
| [Ensemble Mini](https://github.com/graviterra/ensemble-prover/tree/778106baee36a04d6fdc5b86fccf006a41687cbd) | 证明循环 | 3/3 | 65.18 | 27,582 | 4/6 | 393.36 | 159,523 |
| [mini-Lean-agent](https://github.com/TomasOrtega/mini-lean-agent/tree/7911810e626cff81c0de4cbea697110623e6c010) | 证明循环 | 3/3 | 76.05 | 42,307 | 4/6 | 285.36 | — |
| [NEAR AI](https://github.com/nearai/putnambench-deepseek/tree/bedec8e43507a398d873f42a2d33b1f543cee50a) | 证明循环 | 3/3 | 88.79 | 63,640 | 5/6 | 326.44 | — |
| [Apple Hilbert](https://github.com/apple-aiml-research/ml-hilbert/tree/86360f90260613d21e08a001c83971a1998a5b5e) | 证明循环 | 2/3 | 299.14 | 108,060 | — | — | — |
| [AxProverBase](https://github.com/Axiomatic-AI/ax-prover-base/tree/b32351bece93fef1068efa88dcee13c713689330) | 证明循环 | 3/3 | 64.99 | 35,895 | 6/6 | 457.94 | 168,536 |
| [CMU Leanimum](https://github.com/cmu-l3/Leanimum-agent/tree/d12ddf31cfc9beb714fdf8e035aa051ea48a4617) | 证明循环 | 3/3 | 88.85 | 53,835 | 5/6 | 302.64 | — |
| [COPRA](https://github.com/trishullab/copra/tree/a18abf07f8c47dbf8e8f94a8a08d4d65ba6e2efa) | 证明循环 | 3/3 | 84.94 | 67,410 | 4/6 | 880.80 | 770,260 |
| [Discover and Prove](https://github.com/liuchengwucn/discover-and-prove/tree/6dd99de41d837426f67967cea5b667143414afc9) | 证明循环 | 3/3 | 71.12 | 16,209 | 1/6 | 309.14 | 40,102 |
| [AutoLean](https://github.com/T3S1AMAX/autolean/tree/eef6242eb148dec20ffb9f592aaa76a967b01079) | 证明循环 | 3/3 | 34.05 | 20,950 | 6/6 | 310.04 | 95,426 |
| [Goedel-Architect](https://github.com/goedelarchitect/goedel-architect/tree/300d69e97c91a2a498091c898e736af69f391960) | 证明循环 | 2/3 | 698.48 | 103,829 | — | — | — |
| [OpenProver](https://github.com/Kripner/openprover/tree/e200251b34349ab6c34548d30319abde86cb6bc6) | 证明循环 | 3/3 | 807.18 | 418,879 | — | — | — |
| [Humanfia Recursive](https://github.com/humanfia/recursive-lean-prover-flow/tree/0631b189ea4137f93b7e597f03d2bee36bb7f22a) | 单节点 | 3/3 | 218.72 | 111,180 | — | — | — |
| [Meta AutoformBot](https://github.com/facebookresearch/autoform-bot/tree/380e8b76b8fe25d221ec5f99cba626705c1cc175) | 单节点 | 3/3 | 53.43 | 40,276 | 6/6 | 264.76 | 122,061 |
| [Humanfia HOA](https://github.com/humanfia/hoa/tree/656bcc41242d2048f7427cefd064db1476a81485) | 单节点 | 3/3 | 57.50 | 30,456 | 6/6 | 301.04 | 113,476 |
| [Nous Proof Finder](https://github.com/NousResearch/proof-finder/tree/05d96d33b045a668c5a8644f8f550a940fb91f57) | 单节点 | 3/3 | 42.38 | 17,742 | 6/6 | 314.17 | 74,025 |
| [Lean Constellation](https://github.com/iiis-lean/lean-constellation/tree/470fceed0243a71b77ca8e5c857e735d175c8eef) | 单节点 | 3/3 | 66.02 | 33,578 | 6/6 | 496.31 | 187,739 |
| [LEAN-formalization-loop](https://github.com/hregahego/LEAN-formalization-loop/tree/6a25b9c83446eb0ddc8f9a6d7357a2114b36eff7) | 单节点 | 3/3 | 114.62 | 62,433 | 6/6 | 408.69 | 155,165 |
| [LEAP-CLI](https://github.com/billkunghappy/LEAP-CLI/tree/afc016d23579d8236050a157fe6cac8f17b13096) | 单节点 | 2/3 | 53.58 | 98,465 | — | — | — |
| [Numina-Lean-Agent](https://github.com/project-numina/numina-lean-agent/tree/1c9af8a52e715f22fede766425ba3d3b95526132) | 单节点 | 2/3 | 24.34 | 14,914 | — | — | — |
| [MerLean](https://github.com/MerLeanProver/MerLean/tree/4d9c24a72d988e57867d67cd825bd4b0299780c7) | 单节点 | 3/3 | 52.77 | 39,016 | 6/6 | 338.38 | 134,003 |
| [Meta RepoProver](https://github.com/facebookresearch/repoprover/tree/386adba3df572cb71df534add2c764e071898a2e) | 单节点 | 3/3 | 81.79 | 76,637 | 6/6 | 386.34 | 263,670 |
| [LeanMarathon](https://github.com/YuanheZ/LeanMarathon/tree/e2febe2ce717ef5d8410909683f6f5b301bda4c2) | 单节点 | 3/3 | 34.08 | 15,369 | 6/6 | 250.98 | 68,068 |
| [unsorry](https://github.com/agenticsnz/unsorry/tree/46aef4b59ed68d83ee726218332666b70999f208) | 单节点 | 3/3 | 67.92 | 53,419 | 6/6 | 302.45 | 176,030 |
| [Archon Horizon](https://github.com/frenzymath/Archon-Horizon/tree/50989563c6577356cd6fd5c916270d8a031fc2fb) | 单节点 | 3/3 | 40.78 | 15,815 | 6/6 | 307.82 | 72,793 |
| [Archon](https://github.com/frenzymath/Archon/tree/3fe2618870808d8c20912ab8b5aff80af275a1de) | 单节点 | 3/3 | 71.63 | 121,009 | 5/6 | 452.14 | 344,843 |
| [QuickMaths](https://github.com/genproof/QuickMaths/tree/c2dbb59e13b3cce451b86e600345361b34e8c5ba) | 组件诊断 | 3/3 | 39.18 | 27,566 | — | — | — |
| [Eureka](https://github.com/by-eureka/eureka/tree/1f93c28b45e0f1d4c169b9847c28ef29ff790a82) | 组件诊断 | 3/3 | 27.10 | 15,567 | — | — | — |
| [ProofMesh](https://github.com/ProofMesh-org/ProofMesh/tree/555b1d00f5d0c885f3b1423790936026bfc15de1) | 组件诊断 | 3/3 | 25.66 | 15,748 | — | — | — |
| [OpenProof](https://github.com/mxthematic/openproof/tree/d49b7e3223962f806aeabf330f6717b3ecdc914b) | 组件诊断 | 2/3 | 50.74 | 28,939 | — | — | — |
| [TheoremOS](https://github.com/HuggingMath/theorem-os-harness/tree/722038d044062bc514bfb99f3d803c75a2f23e23) | 组件诊断 | 3/3 | 32.20 | 18,332 | — | — | — |
| [Choir](https://github.com/Weber-GeoML/Choir/tree/75bc39e40c55542d445653356778c21ada4a66ff) | 组件诊断 | 3/3 | 30.77 | 20,331 | — | — | — |

</details>

### 四框架试跑与复测

两组试验都使用 Astra，每道题各跑一次。三题试跑记为 `pilot`，追加第四题后的复测记为 `extended`。复测只取扩展实验中四个框架都运行的 Astra 单定理主组。

| 入口 | 三题试跑 | 四题复测 | 实际流程 |
| --- | ---: | ---: | --- |
| Tenon | 3/3 | 4/4 | `fast` 模式、`auto` 策略、单证明者 |
| Archon | 3/3 | 4/4 | 单轮规划、证明、复核 |
| OpenProver | 2/3 | 2/4 | 规划、单执行者、工具调用、复核与总结 |
| Goedel-Architect | 1/3 | 0/4 | 生成蓝图并组装证明，每次检查都重新启动 Lean |

Goedel-Architect 在三题试跑中两次超时，中题只能确认用时至少 420 秒。OpenProver 在分区题中证明了部分引理，截止时还未交付完整文件。赛后人工组合的证明不计分。

## 多文件并发

**每批安排更多目标会更快吗？** 我们用 Astra medium、4 个模型槽、2 个 Lean 槽，在两张依赖图上各跑三轮。128 文件工程的两棵区间树共用一个前提。96 文件工程中，32 条平方差等式同时用于证明上下界。

三套配置各交付 6 个完整工程，每套累计验对 672 个目标、765 条直接引用。时间含首次独立复核，合计使用舍入前的秒数。

| 配置 | 128 文件累计秒数 | 96 文件累计秒数 | 合计秒数 | 响应 | 含缓存 Token | 峰值 RSS（MiB） |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| AutoLean 加外部分层调度 | 329.85 | 349.86 | 679.70 | 78 | 774,638 | 923.28 |
| Archon 并行证明阶段 | 353.07 | 364.13 | 717.20 | 104 | 1,065,613 | 1,217.08 |
| Tenon | 511.85 | 596.78 | 1,108.63 | 223 | 1,522,968 | 3,565.59 |

Tenon 在这两张图上用时最长。Tenon 每批最多 6 个目标，提前起草中间证明，持续发布已证结果，最后执行工程终验和下游调用。AutoLean 每批最多 13 个文件，跨文件调度由宿主完成。Archon 每批最多 8 个文件，由宿主按层组批，跳过自主规划和二次模型复核。

在追加试验 `batch13` 中，Tenon 的分组上限从 6 提高到 13，模型响应从 223 次降至 160 次。96 文件组累计用时降至 405.04 秒，128 文件组却升至 635.62 秒。两张图仍然三轮全过。

**在预算内能交付多少个完整工程？** 与 LeanFlow 的另一组对照使用 8、48、64 文件的区间树，每种配置各跑两轮。8 文件用 Astra，64 文件用 Astra 和 Sol，48 文件用全部三个模型。

Tenon 交付 12/12，独立核验通过 560/560 个节点和 560/560 条指定依赖。LeanFlow 在同一预算内交付 0/12，独立核验通过 35 个节点和 0 条指定依赖。双方最多使用 4 名证明者。LeanFlow 采用 Research 模式，接入层补入题目指定的初始依赖。48 文件组沿用已有依赖计划，省去首次设计。

## 调度策略

### 什么时候开始合成根证明？

**等根目标的直接前提发布后再派工，整图通过数从 0/12 提升到 12/12。** 两版仅调整调度器。Astra 和 Sol 在 64、96 节点的四工作区依赖图上各跑三轮。

在 `auto` 或 `grouped` 策略下，如果预设根目标直接依赖其他工作区的命题，或当前范围内超过 16 个预设目标，Tenon 会等直接前提发布后再派发根证明。中间节点仍可提前试证。见[根目标派发逻辑](../../tenon_runtime/runtime.py)和[回归测试](../../tests/test_root_publication.py)。

| 版本 | 整图通过 | 核验节点 | 核验依赖边 | 根提前派发的工程 | 请求 | 含缓存 Token |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 变更前 | 0/12 | 647/960 | 568/960 | 12/12 | 346 | 2,515,500 |
| 变更后 | 12/12 | 960/960 | 960/960 | 0/12 | 311 | 2,133,551 |

早期版本有 5 次在预检时依赖发生变化，5 次无任务可领取，2 次用完了尝试次数。两版没有共同通过的整图，因此只比较完成度和资源消耗。

### 共用引理的目标要不要一起派发？

在一张含 4 个节点的共享依赖图上，按关联分组的 `grouped` 每轮调用一次模型，平均用时 13.10 秒。逐项证明的 `direct` 每轮调用四次，平均用时 30.77 秒。

五种策略各跑两轮，第二轮反序，10 次均通过。Astra medium 最多使用 4 个模型槽和 2 个 Lean 槽。每轮上限为 6 次请求和 40,000 Token。用时从命令启动算到退出，含框架验收。

| 策略 | 每轮调用 | 平均秒数 | 平均 Token |
| --- | ---: | ---: | ---: |
| solo | 1 | 15.12 | 5,977.5 |
| hierarchical | 4 | 13.49 | 27,058.5 |
| grouped | 1 | 13.10 | 5,978.5 |
| direct | 4 | 30.77 | 33,508.5 |
| auto | 4 | 13.28 | 27,056.5 |

### 模型与 Lean 的并发上限怎么选？

把全部候选到齐的时间与核验结束的时间放在一起看，就能判断主要在等生成还是等核验。[8 次并发试验](slots.csv)每轮给 12 条独立的自然数命题各分派一个证明任务，全部通过。6 个模型槽、3 个 Lean 槽时，第 15.59 秒收到全部候选，第 69.30 秒完成验收。增加到 8 个模型槽、4 个 Lean 槽后，用时为 82.26 秒。同一组 4 / 2 配置两次用时分别为 109.34 和 91.11 秒。

## 复算与数据口径

在仓库根目录使用 Python 3.9 或以上版本运行以下命令。两个脚本只用标准库，离线即可复算。

```sh
python3 docs/benchmarks/summarize.py
python3 docs/benchmarks/summarize.py --suite archon
python3 docs/benchmarks/summarize.py --suite leanflow --model gpt-6.2-sol
python3 docs/benchmarks/summarize.py --suite graph --task sq96
python3 docs/benchmarks/figures.py
```

[统计脚本](summarize.py)从 473 条逐次记录复算各组指标。[绘图脚本](figures.py)更新 [paired.svg](paired.svg) 和 [large.svg](large.svg)，同时打印四档资源表。

### 复算四档单定理的资源消耗

1. 从 [results.csv](results.csv) 选取 `entry=tenon`、`model=gpt-6.3-astra`、`suite` 为 `archon` 或 `leanflow` 的全部 24 次尝试。对照方超出预算的场次也计入。
2. 按 `suite`、`task` 和 `round` 关联 [resources.csv](resources.csv)，补充观测 CPU 秒及输出 Token。按 `task` 汇总框架用时、Token、估算积分和 CPU 秒。各档总数除以 6 得到单次均值，全部合计除以 24。每组内存取最高的 RSS 采样值。
3. 按 [Tenon 的标准积分公式](../../tenon_runtime/report.py)，先用 `fresh = tokens - cached - output` 算未缓存输入，再用 `(200 × fresh + 10 × cached + 1,000 × output) / 1,000,000` 估算积分。试验记录了 Token 用量，未单独计量每次运行实际扣除的订阅额度。

### 如何读逐次结果

- **环境**采用 2026 年 12 月 19 日和 21 日各轮实验的代码快照。测试机为 10 核 Apple M5、24 GiB 内存、macOS，使用 Lean 4.35.0。题目为自建合成题。多组测试同机交错，缓存、主机负载、服务响应和接入方式都会影响时间。
- **预算**按一次尝试计算。单定理为 420 秒、24 次模型调用和 20 万 Token。多文件组为 900 秒、80 次调用和 60 万 Token。一次响应返回时可能已经越过上限。
- **核验**在独立 Lean 进程中检查原命题类型、下游实际调用与公理依赖，允许 `propext`、`Classical.choice` 和 `Quot.sound`。工程组另查指定依赖边。策略与并发试验采用 Tenon 自身的完整验收。
- **通过**由 `status=pass` 表示。独立复核的分组要求核验通过、框架成功交付、计量完整且未超预算。`verified` 单列独立检查结果，空白表示原表未单列该字段。`metered=0` 表示用量记录不完整。大型组有 4 次响应异常，其中两份证明通过独立检查，4 次均计入交付失败。
- **时间**用秒表示。`wall_s` 为框架用时，`verify_s` 为独立复核用时。`archon` 与 `leanflow` 的资源对比只计双方共同通过的配对，降幅为 `1 − Tenon 合计 / 对照合计`。`medium`、`large`、`graph` 和 `batch13` 的累计用时包含首次独立复核。
- **资源**用 `tokens` 记录全部输入和输出，减去 `cached` 即扣除缓存读取。各模型分词、推理和计费方式不同，Token 与费用的降幅可能不同。`peak_mib` 是对进程树采样得到的常驻内存峰值，共享页可能重复计入，短进程可能漏采。
