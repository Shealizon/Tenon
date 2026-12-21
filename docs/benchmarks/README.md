# Tenon 证明效率与调度实验

[逐次结果](results.csv) · [32 个外部项目的版本与接入方式](entries.csv) · [并发试验](slots.csv) · [统计脚本](summarize.py)

本组实验分别测量给定 Lean 声明后的求证效率、多文件工程的交付能力和调度策略的影响。每次使用新工作区。单定理组固定声明和假设，工程组还固定指定依赖。多次运行同一道题用于观察波动。

## 同模型配对

每轮用 4 道列表题，从反转拼接、映射累加、分区守恒到带状态的分段合并。每道题在 3 个模型上各运行 3 次，同题、同模型、同重复编号为一对。两轮各自重新运行 Tenon。模型为 GPT-6.3 Astra、GPT-6.2 Sol 的 medium 档和 Kimi K3.1 Pro 的 high 档。

| 对照 | 预算内交付，Tenon / 对照 | 独立核验通过，Tenon / 对照 | 共同交付 |
| --- | ---: | ---: | ---: |
| [Archon 0.3.3](https://github.com/frenzymath/Archon/tree/3fe2618870808d8c20912ab8b5aff80af275a1de) | 33/36 · 27/36 | 34/36 · 27/36 | 27 对 |
| [LeanFlow 0.3.0](https://github.com/epfl-lara/LeanFlow/tree/9a2b6b47ac0b54c2478088a4f6bfb44130f1d650) | 34/36 · 18/36 | 35/36 · 30/36 | 18 对 |

交付率包含全部尝试。下表只比较双方都在预算内交付的配对，累计框架时间包含各自的内部核验，独立复核另计。

| 配对组 | 入口 | 框架秒数 | 模型调用 | 含缓存 Token | 扣除缓存读取 | 峰值 RSS，MiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 27 对 | Tenon | 602.99 | 37 | 251,733 | 150,132 | 1,436.88 |
| | Archon | 1,093.35 | 83 | 1,065,438 | 871,134 | 529.94 |
| 18 对 | Tenon | 358.68 | 24 | 148,436 | 102,290 | 1,423.78 |
| | LeanFlow | 1,571.43 | 175 | 2,263,026 | 281,022 | 4,882.05 |

- **Archon 组**的 27 对中，Tenon 累计框架时间少 44.85%，含缓存 Token 少 76.37%，峰值 RSS 为对照的 2.71 倍。Tenon 用一个证明者直接试证固定声明，Archon 单轮执行规划、最多三次正文尝试和复核。
- **LeanFlow 组**的 18 对中，Tenon 累计框架时间少 77.18%，含缓存 Token 少 93.44%，扣除缓存读取后少 63.60%。LeanFlow 用 Standard 模式与一个证明者。Sol 的 12 对中，双方各有 12 份正确答卷，LeanFlow 有 11 份超过含缓存 Token 上限。
- **超限的正确答卷**会保留独立通过记录。Archon 组中，Tenon 有一次用 Kimi 完成分段合并证明，用量为 204,693 Token，超出上限 4,693。此次计入预算失败。

## 中型与大型单定理

统一使用 GPT-6.3 Astra medium。中型组包括列表折叠、指数下界和唯一原像三题，各一轮。33 个入口覆盖 2 个控制器、11 个证明循环、14 个单节点流程和 6 项组件诊断。**99 次运行通过 94 次，28 个入口三题全过**。组件诊断只测试指定部件。

大型组从中型全过的非诊断入口中，选取累计时间不超过这批入口中位数两倍的 20 个。每个入口对 Pell 递推和有序列表区间分段各做三轮。120 次运行通过 106 次，13 个入口全过。Tenon 的 **6 次累计用时 159.21 秒、65,648 Token**，两项在 13 个全过入口中最低。扣除缓存读取后，LeanMarathon 为 41,444 Token，低于 Tenon 的 45,887。

<details>
<summary>展开 33 个入口的逐组结果和上游版本</summary>

时间为该入口本组全部尝试的框架墙钟加首次独立复核，单位为秒。失败可能提前退出，比较速度时应选取共同通过的题目。大型组有 4 次响应链路异常，用量不全的汇总留空。未进入大型组的入口以横线标记。

| 入口 | 接入范围 | 中型通过 | 中型秒数 | 中型 Token | 大型通过 | 大型秒数 | 大型 Token |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Tenon](../../README.md) | 控制器 | 3/3 | 37.33 | 19,919 | 6/6 | 159.21 | 65,648 |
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

另外两组四框架试验各题仅跑一次，使用同一 Astra 模型。三题试跑和追加第四道题的复测分别记为 `pilot` 与 `extended`。后者只取扩展实验中四个框架都运行的 Astra 单定理主组。

| 入口 | 三题试跑 | 四题复测 | 实际流程 |
| --- | ---: | ---: | --- |
| Tenon | 3/3 | 4/4 | fast、auto、单证明者 |
| Archon | 3/3 | 4/4 | 单轮规划、证明、复核 |
| OpenProver | 2/3 | 2/4 | 规划、单执行者、工具调用、复核与总结 |
| Goedel-Architect | 1/3 | 0/4 | 蓝图和组装，Lean 每次检查都冷启动 |

Goedel-Architect 的三题试跑中有两次超时，中题只记录到 420 秒的下界。OpenProver 在分区题中已证明部分引理，截止时未交付完整文件。赛后人工组合的证明不计分。

## 多文件并发

**区间树与平方差两张图**每张各跑三轮，使用 Astra medium，4 个模型槽、2 个 Lean 槽。128 文件的两棵区间树共用一个前提。96 文件的平方差图有 32 条等式同时用于证明上下界。三种配置都交付了 6 个完整工程，每种累计验对 672 个目标、765 条直接引用。此处也计入首次独立复核。

| 配置 | 128 文件累计秒数 | 96 文件累计秒数 | 合计秒数 | 响应 | 含缓存 Token | 峰值 RSS，MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| AutoLean 加外部分层调度 | 329.85 | 349.86 | 679.70 | 78 | 774,638 | 923.28 |
| Archon 并行证明阶段 | 353.07 | 364.13 | 717.20 | 104 | 1,065,613 | 1,217.08 |
| Tenon | 511.85 | 596.78 | 1,108.63 | 223 | 1,522,968 | 3,565.59 |

Tenon 在这两张图上耗时最长。Tenon 每批上限 6 个目标，保留中间证明提前起草、持续发布、工程终验和下游调用。AutoLean 每批最多 13 个文件，跨文件调度由宿主完成。Archon 每组最多 8 个文件，由宿主按层组批，跳过自主规划和二次模型复核。合计使用舍入前的秒数。

**扩大批次的追加试验**单列为 `batch13`。把 Tenon 的分组上限从 6 提高到 13 后，响应从 223 次降至 160 次。96 文件组累计降至 405.04 秒，128 文件组反而升至 635.62 秒。两张图均维持三轮全过。

**与 LeanFlow 的另一组对照**使用 8、48、64 文件的区间树，每个配置各两轮。8 文件用 Astra，64 文件用 Astra 和 Sol，48 文件用全部三个模型。Tenon 交付 12/12，独立核验通过 560/560 个节点和 560/560 条边。LeanFlow 在同一预算内交付 0/12，独立核验通过 35 个节点和 0 条指定边。双方最多 4 名证明者。LeanFlow 使用 Research 模式，适配层补入题目指定的初始依赖，48 文件组采用已有依赖计划，省去首次设计。

## 调度策略

**根证明何时开始。** 两个模型 Astra 和 Sol 在 64、96 节点的四工作区图上各跑三轮。两个版本仅调整调度器。新版在 `auto` 或 `grouped` 策略下，对跨工作区依赖或范围内超过 16 个预设目标的工程，等直接前提发布后再派发预设根的合成任务。中间节点仍可提前试证。见[根目标派发逻辑](../../tenon_runtime/runtime.py)和[回归测试](../../tests/test_root_publication.py)。

| 版本 | 整图通过 | 核验节点 | 核验依赖边 | 根提前派发的工程 | 请求 | 含缓存 Token |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 变更前 | 0/12 | 647/960 | 568/960 | 12/12 | 346 | 2,515,500 |
| 变更后 | 12/12 | 960/960 | 960/960 | 0/12 | 311 | 2,133,551 |

早期版本有 5 次预检时依赖变化、5 次无可领取任务、2 次尝试次数耗尽。两版没有共同通过的整图，故只比较完成度和资源消耗。

**共享引理如何分组。** 在 4 节点共享依赖图上，Astra medium 使用最多 4 个模型槽和 2 个 Lean 槽。五种策略各跑两轮，第二轮反序，10 次均通过。每轮最多 6 次请求、40,000 Token。耗时从命令启动到退出，含框架验收。

| 策略 | 每轮调用 | 平均秒数 | 平均 Token |
| --- | ---: | ---: | ---: |
| solo | 1 | 15.12 | 5,977.5 |
| hierarchical | 4 | 13.49 | 27,058.5 |
| grouped | 1 | 13.10 | 5,978.5 |
| direct | 4 | 30.77 | 33,508.5 |
| auto | 4 | 13.28 | 27,056.5 |

**模型与 Lean 名额如何搭配。** 在 [8 次并发试验](slots.csv)中，每轮给 12 条独立自然数命题各分派一个证明任务，全部通过。6 个模型槽与 3 个 Lean 槽的组合在第 15.59 秒收到全部候选，第 69.30 秒完成验收。增加到 8 个模型槽和 4 个 Lean 槽后，用时为 82.26 秒。同一 4 / 2 配置两次用时分别为 109.34 和 91.11 秒。选并发时可同时观察候选到齐和核验结束的时间，判断瓶颈在生成还是核验。

## 复算与数据口径

在仓库根目录使用 Python 3.9 或以上版本。脚本从 [473 条逐次结果](results.csv)重新计算分组指标，无需模型或 Lean。

```sh
python3 docs/benchmarks/summarize.py
python3 docs/benchmarks/summarize.py --suite archon
python3 docs/benchmarks/summarize.py --suite leanflow --model gpt-6.2-sol
python3 docs/benchmarks/summarize.py --suite graph --task sq96
```

- **环境**沿用 2026 年 12 月 19 日和 21 日各轮实验的代码快照。测试机为 10 核 Apple M5、24 GiB、macOS，Lean 4.35.0。使用自建合成题。多组测试同机交错，缓存、主机负载、服务响应和适配器都会影响时间。
- **预算**按一次尝试计算。单定理为 420 秒、24 次模型调用和 20 万 Token。多文件组为 900 秒、80 次调用和 60 万 Token。响应完成时可能已经越过上限。
- **核验**在独立 Lean 进程中检查原命题类型、下游实际调用与公理依赖，允许 `propext`、`Classical.choice` 和 `Quot.sound`。工程组另查指定依赖边。策略与并发试验采用 Tenon 自身的完整验收。
- **通过**由 `status=pass` 表示。独立复核的分组还要求框架成功交付、计量完整且未超预算。`verified` 单列独立检查结果，空白表示原表未单列该字段。`metered=0` 表示用量记录不完整。四个大型单题场次在响应链路上出现异常，其中两份答卷通过了独立检查，均计入交付失败。
- **时间**用秒表示。`wall_s` 为框架墙钟，`verify_s` 为独立复核。`archon` 与 `leanflow` 的资源对照只计共同通过的配对，降幅为 1 减去 Tenon 合计与对照合计之比。`medium`、`large`、`graph` 和 `batch13` 的累计耗时包含首次独立复核。
- **资源**用 `tokens` 记录含缓存输入和输出的总量，`cached` 为从中可扣除的缓存读取。模型的分词、推理和计费方式不同，Token 降幅不等于费用降幅。`peak_mib` 为进程树采样的 RSS 峰值，共享页可能重复计入。
