# Tenon benchmarks

[简体中文](README.zh-CN.md)

[473 runs](results.csv) · [Versions and integration details for 32 other projects](entries.csv) · [CPU time and output tokens](resources.csv) · [8 concurrency trials](slots.csv) · [Reproduce the results](#reproduce-the-results)

**Tenon finished faster and used fewer tokens in each of the 45 pairs where both systems delivered a proof within budget.** On projects with shared lemmas, waiting for the root’s direct dependencies raised the number of fully verified graphs from 0/12 to 12/12.

Use the [paired comparisons](#paired-comparisons) to estimate the time and tokens needed for a single theorem. For larger projects, compare [batch sizes](#multi-file-projects) and [scheduling strategies](#scheduling). Each run started in a fresh workspace with fixed statements and hypotheses. The project tests also specified which lemmas each proof had to use.

## Paired comparisons

We ran Tenon separately against Archon and LeanFlow. Each comparison covered four list theorems, three models and three repetitions per combination. A pair shares the same theorem, model and repetition number. We used medium reasoning effort for GPT-6.3 Astra and GPT-6.2 Sol and high effort for Kimi K3.1 Pro.

| Comparison | Within budget, Tenon / other | Passed independent checks, Tenon / other | Both within budget |
| --- | ---: | ---: | ---: |
| [Archon 0.3.3](https://github.com/frenzymath/Archon/tree/3fe2618870808d8c20912ab8b5aff80af275a1de) | 33/36 · 27/36 | 34/36 · 27/36 | 27 |
| [LeanFlow 0.3.0](https://github.com/epfl-lara/LeanFlow/tree/9a2b6b47ac0b54c2478088a4f6bfb44130f1d650) | 34/36 · 18/36 | 35/36 · 30/36 | 18 |

Delivery rates count every attempt. The [time and token comparison](paired.svg) covers only pairs where both systems passed within budget. Elapsed time includes the framework’s own checks. We timed independent verification separately.

| Pairs | System | Elapsed (s) | Model calls | Total tokens | Tokens excluding cache reads | Peak RSS (MiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 27 | Tenon | 602.99 | 37 | 251,733 | 150,132 | 1,436.88 |
| | Archon | 1,093.35 | 83 | 1,065,438 | 871,134 | 529.94 |
| 18 | Tenon | 358.68 | 24 | 148,436 | 102,290 | 1,423.78 |
| | LeanFlow | 1,571.43 | 175 | 2,263,026 | 281,022 | 4,882.05 |

- **Archon.** Across 27 pairs, Tenon used 44.85% less time and 76.37% fewer tokens. Its peak RSS was 2.71 times Archon’s. Tenon assigned one prover to the given statement. Archon ran one cycle of planning, up to three proof attempts and review.
- **LeanFlow.** Across 18 pairs, Tenon used 77.18% less time and 93.44% fewer tokens. Excluding cache reads, the token difference was 63.60%. LeanFlow ran in Standard mode with one prover. Both systems produced correct proofs on all 12 Sol runs, but 11 LeanFlow runs exceeded the token limit when cache reads counted.
- **Correct proofs over budget.** In the Archon comparison, Tenon solved the stateful list problem with Kimi in 204,693 tokens. That proof passed independent verification but exceeded the budget by 4,693 tokens.

### What one theorem costs

The [resource table](../../README.md) covers all 24 Tenon runs with GPT-6.3 Astra in these two comparisons. We used four list theorems written for these experiments using only Lean’s `Init` library. The first three come from the pilot and the fourth from the extended trial. Each size represents one theorem, repeated three times per comparison. The task IDs match [results.csv](results.csv).

| Size and task ID | Lean theorem | Proof obligations |
| --- | --- | --- |
| Small · `small` | `rev_join` | Show how reversing a concatenation changes the order of the two lists. |
| Medium · `medium` | `rev_acc` | Show that a left fold produces the reversed mapped list followed by the initial accumulator. |
| Large · `large` | `rev_partition` | Characterize both outputs of a partition and prove that it preserves total length, counts and membership. |
| Extra large · `xl` | `route_chunks` | Combine two chunks processed with a Boolean state. Prove the final state, both output lists, parity, length, counts and membership. |

The [reproduction steps](#reproduce-the-results) show how to compute totals and per-run means from the two CSV files. Tenon used `fast` mode, the `auto` strategy, one model slot and one Lean slot. All 24 runs passed. Together they took 589.37 seconds of framework time and used 303,953 tokens. The small task used more tokens than the medium one. Two of its six runs needed a second model call, while the medium task took one call each time.

## Medium and large theorems

We tested 33 configurations with GPT-6.3 Astra at medium effort. The medium suite ran three tasks once each. They covered a list fold, a linear lower bound for an exponential and uniqueness of a preimage. **94 of 99 runs passed, with 28 configurations solving all three tasks.** The configurations included 2 controllers, 11 proof loops, 14 workflows for a single proof node and 6 tests of individual components.

For the large suite, we took the 23 configurations that passed all three tasks after excluding component tests. We kept the 20 whose total time was at most twice the median of those 23. Each ran three attempts on a Pell recurrence and three on splitting a sorted list into intervals.

**106 of 120 runs passed.** Among the [13 configurations that passed all six runs](large.svg), Tenon had the lowest total time and token count at **159.21 seconds and 65,648 tokens**. Excluding cache reads, LeanMarathon used 41,444 tokens and Tenon used 45,887.

<details>
<summary>Results and upstream revisions for all 33 configurations</summary>

Each time includes all attempts in that suite and their first independent checks. A failed attempt can stop early, so compare speed on tasks that both configurations solved. A dash marks an untested configuration or an incomplete token count. Four large-suite runs encountered errors while receiving model responses.

| Project | Scope | Medium passed | Seconds | Tokens | Large passed | Seconds | Tokens |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Tenon](../../README.md) | Controller | 3/3 | 37.33 | 19,919 | 6/6 | 159.21 | 65,648 |
| [EPFL LeanFlow](https://github.com/epfl-lara/LeanFlow/tree/9a2b6b47ac0b54c2478088a4f6bfb44130f1d650) | Controller | 3/3 | 163.36 | 399,663 | — | — | — |
| [Ensemble Mini](https://github.com/graviterra/ensemble-prover/tree/778106baee36a04d6fdc5b86fccf006a41687cbd) | Proof loop | 3/3 | 65.18 | 27,582 | 4/6 | 393.36 | 159,523 |
| [mini-Lean-agent](https://github.com/TomasOrtega/mini-lean-agent/tree/7911810e626cff81c0de4cbea697110623e6c010) | Proof loop | 3/3 | 76.05 | 42,307 | 4/6 | 285.36 | — |
| [NEAR AI](https://github.com/nearai/putnambench-deepseek/tree/bedec8e43507a398d873f42a2d33b1f543cee50a) | Proof loop | 3/3 | 88.79 | 63,640 | 5/6 | 326.44 | — |
| [Apple Hilbert](https://github.com/apple-aiml-research/ml-hilbert/tree/86360f90260613d21e08a001c83971a1998a5b5e) | Proof loop | 2/3 | 299.14 | 108,060 | — | — | — |
| [AxProverBase](https://github.com/Axiomatic-AI/ax-prover-base/tree/b32351bece93fef1068efa88dcee13c713689330) | Proof loop | 3/3 | 64.99 | 35,895 | 6/6 | 457.94 | 168,536 |
| [CMU Leanimum](https://github.com/cmu-l3/Leanimum-agent/tree/d12ddf31cfc9beb714fdf8e035aa051ea48a4617) | Proof loop | 3/3 | 88.85 | 53,835 | 5/6 | 302.64 | — |
| [COPRA](https://github.com/trishullab/copra/tree/a18abf07f8c47dbf8e8f94a8a08d4d65ba6e2efa) | Proof loop | 3/3 | 84.94 | 67,410 | 4/6 | 880.80 | 770,260 |
| [Discover and Prove](https://github.com/liuchengwucn/discover-and-prove/tree/6dd99de41d837426f67967cea5b667143414afc9) | Proof loop | 3/3 | 71.12 | 16,209 | 1/6 | 309.14 | 40,102 |
| [AutoLean](https://github.com/T3S1AMAX/autolean/tree/eef6242eb148dec20ffb9f592aaa76a967b01079) | Proof loop | 3/3 | 34.05 | 20,950 | 6/6 | 310.04 | 95,426 |
| [Goedel-Architect](https://github.com/goedelarchitect/goedel-architect/tree/300d69e97c91a2a498091c898e736af69f391960) | Proof loop | 2/3 | 698.48 | 103,829 | — | — | — |
| [OpenProver](https://github.com/Kripner/openprover/tree/e200251b34349ab6c34548d30319abde86cb6bc6) | Proof loop | 3/3 | 807.18 | 418,879 | — | — | — |
| [Humanfia Recursive](https://github.com/humanfia/recursive-lean-prover-flow/tree/0631b189ea4137f93b7e597f03d2bee36bb7f22a) | Single node | 3/3 | 218.72 | 111,180 | — | — | — |
| [Meta AutoformBot](https://github.com/facebookresearch/autoform-bot/tree/380e8b76b8fe25d221ec5f99cba626705c1cc175) | Single node | 3/3 | 53.43 | 40,276 | 6/6 | 264.76 | 122,061 |
| [Humanfia HOA](https://github.com/humanfia/hoa/tree/656bcc41242d2048f7427cefd064db1476a81485) | Single node | 3/3 | 57.50 | 30,456 | 6/6 | 301.04 | 113,476 |
| [Nous Proof Finder](https://github.com/NousResearch/proof-finder/tree/05d96d33b045a668c5a8644f8f550a940fb91f57) | Single node | 3/3 | 42.38 | 17,742 | 6/6 | 314.17 | 74,025 |
| [Lean Constellation](https://github.com/iiis-lean/lean-constellation/tree/470fceed0243a71b77ca8e5c857e735d175c8eef) | Single node | 3/3 | 66.02 | 33,578 | 6/6 | 496.31 | 187,739 |
| [LEAN-formalization-loop](https://github.com/hregahego/LEAN-formalization-loop/tree/6a25b9c83446eb0ddc8f9a6d7357a2114b36eff7) | Single node | 3/3 | 114.62 | 62,433 | 6/6 | 408.69 | 155,165 |
| [LEAP-CLI](https://github.com/billkunghappy/LEAP-CLI/tree/afc016d23579d8236050a157fe6cac8f17b13096) | Single node | 2/3 | 53.58 | 98,465 | — | — | — |
| [Numina-Lean-Agent](https://github.com/project-numina/numina-lean-agent/tree/1c9af8a52e715f22fede766425ba3d3b95526132) | Single node | 2/3 | 24.34 | 14,914 | — | — | — |
| [MerLean](https://github.com/MerLeanProver/MerLean/tree/4d9c24a72d988e57867d67cd825bd4b0299780c7) | Single node | 3/3 | 52.77 | 39,016 | 6/6 | 338.38 | 134,003 |
| [Meta RepoProver](https://github.com/facebookresearch/repoprover/tree/386adba3df572cb71df534add2c764e071898a2e) | Single node | 3/3 | 81.79 | 76,637 | 6/6 | 386.34 | 263,670 |
| [LeanMarathon](https://github.com/YuanheZ/LeanMarathon/tree/e2febe2ce717ef5d8410909683f6f5b301bda4c2) | Single node | 3/3 | 34.08 | 15,369 | 6/6 | 250.98 | 68,068 |
| [unsorry](https://github.com/agenticsnz/unsorry/tree/46aef4b59ed68d83ee726218332666b70999f208) | Single node | 3/3 | 67.92 | 53,419 | 6/6 | 302.45 | 176,030 |
| [Archon Horizon](https://github.com/frenzymath/Archon-Horizon/tree/50989563c6577356cd6fd5c916270d8a031fc2fb) | Single node | 3/3 | 40.78 | 15,815 | 6/6 | 307.82 | 72,793 |
| [Archon](https://github.com/frenzymath/Archon/tree/3fe2618870808d8c20912ab8b5aff80af275a1de) | Single node | 3/3 | 71.63 | 121,009 | 5/6 | 452.14 | 344,843 |
| [QuickMaths](https://github.com/genproof/QuickMaths/tree/c2dbb59e13b3cce451b86e600345361b34e8c5ba) | Component test | 3/3 | 39.18 | 27,566 | — | — | — |
| [Eureka](https://github.com/by-eureka/eureka/tree/1f93c28b45e0f1d4c169b9847c28ef29ff790a82) | Component test | 3/3 | 27.10 | 15,567 | — | — | — |
| [ProofMesh](https://github.com/ProofMesh-org/ProofMesh/tree/555b1d00f5d0c885f3b1423790936026bfc15de1) | Component test | 3/3 | 25.66 | 15,748 | — | — | — |
| [OpenProof](https://github.com/mxthematic/openproof/tree/d49b7e3223962f806aeabf330f6717b3ecdc914b) | Component test | 2/3 | 50.74 | 28,939 | — | — | — |
| [TheoremOS](https://github.com/HuggingMath/theorem-os-harness/tree/722038d044062bc514bfb99f3d803c75a2f23e23) | Component test | 3/3 | 32.20 | 18,332 | — | — | — |
| [Choir](https://github.com/Weber-GeoML/Choir/tree/75bc39e40c55542d445653356778c21ada4a66ff) | Component test | 3/3 | 30.77 | 20,331 | — | — | — |

</details>

### Four-system trials

In two earlier comparisons, each system ran once per theorem with Astra. The `pilot` suite used three tasks. The `extended` suite adds the fourth and includes only the Astra single-theorem runs shared by all four systems.

| System | Three tasks | Four tasks | Workflow tested |
| --- | ---: | ---: | --- |
| Tenon | 3/3 | 4/4 | `fast` mode, `auto` strategy, one prover |
| Archon | 3/3 | 4/4 | One cycle of planning, proving and review |
| OpenProver | 2/3 | 2/4 | Planning, one worker, tool calls, review and summary |
| Goedel-Architect | 1/3 | 0/4 | Blueprint generation and assembly, starting Lean from scratch for each check |

Goedel-Architect timed out twice in the pilot. For the medium task we know only that it ran for at least 420 seconds. OpenProver proved some lemmas for the partition task but missed the deadline for the complete file. The scores exclude proofs assembled manually after the deadline.

## Multi-file projects

**Do larger batches help?** With Astra at medium effort, four model slots and two Lean slots, we ran two dependency graphs three times each. In the 128-file project, two interval trees share one premise. In the 96-file project, 32 identities for differences of squares each contribute to both an upper and a lower bound.

All three configurations finished all six runs. For each configuration, independent checks confirmed 672 goals and 765 direct references. Times include the first independent check. We added unrounded times before rounding the totals.

| Configuration | 128 files (s) | 96 files (s) | Total (s) | Responses | Total tokens | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| AutoLean with external scheduling by dependency level | 329.85 | 349.86 | 679.70 | 78 | 774,638 | 923.28 |
| Archon parallel proving stage | 353.07 | 364.13 | 717.20 | 104 | 1,065,613 | 1,217.08 |
| Tenon | 511.85 | 596.78 | 1,108.63 | 223 | 1,522,968 | 3,565.59 |

Tenon took the longest on both graphs. It grouped up to six goals, drafted intermediate proofs early, published results as they became available and checked the whole project and its downstream uses. The host scheduled AutoLean in batches of up to 13 files. It grouped Archon’s files by dependency level, up to eight at a time, skipping autonomous planning and a second model review.

In the follow-up trials (`batch13`), raising Tenon’s limit from 6 to 13 cut the number of model responses from 223 to 160. Total time fell to 405.04 seconds on the 96-file graph and rose to 635.62 seconds on the 128-file graph. Both graphs passed all three repetitions.

**How many projects finished within budget?** A separate comparison with LeanFlow used interval trees of 8, 48 and 64 files. We ran each configuration twice, using Astra on 8 files, Astra and Sol on 64 files, and all three models on 48 files.

Tenon delivered 12 of 12 projects. Independent checks confirmed all 560 nodes and 560 required references. LeanFlow delivered 0 of 12 within budget, with 35 verified nodes and 0 required references confirmed. Each system could use up to four provers. LeanFlow ran in Research mode. The adapter supplied the initial dependencies, and the 48-file runs reused the given dependency plan to skip the first planning step.

## Scheduling

### When should the root proof start?

**Waiting for the root’s direct dependencies raised the number of complete projects from 0/12 to 12/12.** We changed only the scheduler. Astra and Sol each ran three trials on graphs of 64 and 96 nodes spread across four workspaces.

In `auto` and `grouped` mode, Tenon waits for the direct prerequisites of a predefined root to be published before assigning the root proof. This rule applies when those dependencies cross workspaces or the current scope contains more than 16 predefined goals. Provers can still draft intermediate results early. See the [scheduler](../../tenon_runtime/runtime.py) and [regression tests](../../tests/test_root_publication.py).

| Scheduler | Complete graphs | Verified nodes | Verified edges | Graphs with an early root assignment | Requests | Total tokens |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Before | 0/12 | 647/960 | 568/960 | 12/12 | 346 | 2,515,500 |
| After | 12/12 | 960/960 | 960/960 | 0/12 | 311 | 2,133,551 |

In the earlier version, dependencies changed during preflight in five runs, no task was available to claim in five, and two exhausted their attempts. With no complete graphs shared by both versions, we compare completion and resource use only.

### Should related goals share a model call?

On a four-node graph with a shared lemma, `grouped` used one call per run and averaged 13.10 seconds. Proving each goal separately with `direct` took four calls and 30.77 seconds on average.

We ran the five strategies twice with Astra at medium effort, reversing the order in the second round. All ten runs passed. Each run allowed four model slots, two Lean slots, six requests and 40,000 tokens. Timing covered the full command, including Tenon’s final checks.

| Strategy | Calls per run | Mean seconds | Mean tokens |
| --- | ---: | ---: | ---: |
| solo | 1 | 15.12 | 5,977.5 |
| hierarchical | 4 | 13.49 | 27,058.5 |
| grouped | 1 | 13.10 | 5,978.5 |
| direct | 4 | 30.77 | 33,508.5 |
| auto | 4 | 13.28 | 27,056.5 |

### How many slots should you use?

Compare when the last candidate arrives with when verification finishes. In [eight concurrency trials](slots.csv), each run assigned one task to each of 12 independent theorems about natural numbers. All passed. With six model slots and three Lean slots, all candidates arrived by 15.59 seconds and verification finished at 69.30 seconds. Increasing the limits to eight and four took 82.26 seconds. Two trials with four model slots and two Lean slots took 109.34 and 91.11 seconds.

## Reproduce the results

Run these commands from the repository root with Python 3.9 or later. Both scripts use only the standard library and work offline.

```sh
python3 docs/benchmarks/summarize.py
python3 docs/benchmarks/summarize.py --suite archon
python3 docs/benchmarks/summarize.py --suite leanflow --model gpt-6.2-sol
python3 docs/benchmarks/summarize.py --suite graph --task sq96
python3 docs/benchmarks/figures.py
```

[summarize.py](summarize.py) groups the 473 runs by suite. [figures.py](figures.py) rebuilds [paired.svg](paired.svg) and [large.svg](large.svg) and prints the resource table.

### Calculate resource use for the four sizes

1. In [results.csv](results.csv), select `entry=tenon`, `model=gpt-6.3-astra` and `suite` equal to `archon` or `leanflow`. Keep all 24 attempts, including runs where the other system missed the budget.
2. Join [resources.csv](resources.csv) on `suite`, `task` and `round` for observed CPU seconds and output tokens. Group by `task`. Sum elapsed seconds, tokens, estimated credits and CPU seconds, then divide by six for each size or by 24 overall. Use the highest RSS sample for each group.
3. To estimate [Tenon’s standard credits](../../tenon_runtime/report.py), calculate `fresh = tokens - cached - output`. Apply `(200 × fresh + 10 × cached + 1,000 × output) / 1,000,000`. The benchmark recorded token usage. Actual subscription deductions per run were unavailable.

### How to read the numbers

- **Environment.** The runs used code snapshots from December 19 and 21, 2026 on a 10-core Apple M5 with 24 GiB of memory, macOS and Lean 4.35.0. We wrote synthetic tasks for these tests. Runs overlapped on the same host. Cache hits, host load, service latency and adapters can affect timing.
- **Budgets.** Single-theorem trials allowed 420 seconds, 24 model calls and 200,000 tokens per attempt. Multi-file projects allowed 900 seconds, 80 calls and 600,000 tokens. A response can push usage over the limit.
- **Verification.** A separate Lean process checked the original theorem type, downstream use and axiom dependencies. Allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. Project checks also verified the required dependency edges. Strategy and concurrency trials used Tenon’s own end-to-end checks.
- **Scoring.** `status=pass` marks a successful run. For independently checked suites, a pass requires a verified proof, successful delivery, complete metering and compliance with the budget. `verified` records the independent result when available. `metered=0` means incomplete usage data. Two of the four large-suite runs with response errors passed independent verification. All four counted as delivery failures.
- **Time.** `wall_s` measures elapsed framework time and `verify_s` measures independent checking time. The `archon` and `leanflow` resource comparisons use pairs that passed on both sides. The reduction is `1 − Tenon total / comparison total`. The `medium`, `large`, `graph` and `batch13` totals include the first independent check.
- **Resources.** `tokens` counts input and output, including cache reads. Subtract `cached` to exclude those reads. Tokenization, reasoning and billing vary across models, so token savings and cost savings can differ. `peak_mib` is the highest sampled resident memory across the process tree. Shared pages can count more than once, and sampling can miss short-lived processes.
