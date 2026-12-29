# Tenon

[简体中文](README.zh-CN.md) · [Proof replay](https://shealizon.github.io/Tenon-Panel/examples/kakeya/?opening=home&play=1&lang=en) · [FAQ](#faq) · [Benchmarks](docs/benchmarks/) · [Quick setup](#quick-setup) · [CLI](docs/CLI.md) · [Agent API](docs/API.md)

**Tenon is a multi-agent framework for proving mathematical results in Lean 4.** Give it a single problem or a paper. A language model extracts the mathematical claims, and Tenon organizes their proofs into a directed acyclic graph (DAG). Each node records a claim, the lemmas it needs and the Lean declaration that proves it.

- **Use model and CPU time in parallel.** When one agent is waiting for Lean, another can use its model slot. Tenon schedules model requests and Lean checks separately and adjusts the number of concurrent checks to the load on your machine.
- **Control costs.** Group related goals, reuse cached context and choose a model for each role. You can cap requests, tokens or API spend. Once a limit is reached, Tenon pauses new requests.
- **Keep useful work when a proof fails.** If an agent disproves a proposed lemma, the manager can replace that part of the argument and retain the lemmas that still apply. Checkpoints let you resume a long proof after an interruption.
- **Scale from one theorem to a paper.** A short problem can go directly to one prover. On a larger project, agents work on separate branches and share common lemmas. A parent proof can be checked conditionally while other agents prove its premises.
- **Decide when to intervene.** Confirm the task and let the agents work, or ask them to prioritize a bottleneck, supply a reference or change the budget. [Tenon Panel](https://github.com/Shealizon/Tenon-Panel) lets you follow each decision from the conversation to the proof graph and Lean source.
- **Use your own agent.** The [CLI](docs/CLI.md) and [Python API](docs/API.md) let your agent create a project, inspect the proof graph and retrieve verified Lean files.

**Start with an agent.** Send this to Codex or another agent with local terminal access.

> Use [Tenon Skill](https://github.com/Shealizon/Tenon-Skill) to install Tenon and open my local workspace. Check Lean with a small example before using a model.

For a terminal or a Mac, see [Quick setup](#quick-setup). To try the proof graph right away, [open the Kakeya replay](https://shealizon.github.io/Tenon-Panel/examples/kakeya/?opening=home&play=1&lang=en).

## Changes in 0.23.0

- A blocked task no longer ends the whole run on its own. The scheduler rechecks other work and records the distinct failed candidates and active prover time behind a stall decision.
- A prover can check a proposed edit before saving it. Long drafts can be read in pages. Replacing a multi-file draft requires confirmation tied to the current inputs.
- A verified refutation of a subgoal goes back to its callers. The delivery report distinguishes it from a refutation of the requested result.
- When only a wait explanation changes, large verification batches can reuse existing results after checking their dependencies. Changed inputs or incomplete evidence trigger a fresh check.

See [runtime decisions](docs/RuntimeProgress.zh-CN.md) and the [tool contract](docs/API.md) in Chinese. Install the matching 0.23.0 Panel if you use the desktop interface.

## Performance and resource usage

The following measurements come from earlier builds. They do not measure 0.23.0.

I ran four list theorems of increasing scope six times each. **All 24 runs passed independent Lean checks within budget.** The table shows the mean per run and the highest sampled memory use in each group.

| Theorem | Time (s) | Tokens | Credits¹ | CPU (s) | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Small · reverse a concatenation | 13.74 | 9,242 | 1.20 | 4.75 | 1,397.59 |
| Medium · reverse-map with an accumulator | 13.82 | 6,582 | 1.11 | 4.61 | 1,365.78 |
| Large · prove partition invariants | 21.78 | 7,170 | 1.85 | 4.85 | 1,406.80 |
| Extra large · merge stateful chunks | 48.89 | 27,665 | 3.99 | 19.43 | 1,423.78 |

I used `gpt-6.3-astra` at medium reasoning effort, Lean 4.35.0 and a 10-core Apple M5 with 24 GiB of memory running macOS 27.0. Tenon ran in `fast` mode with `auto` strategy, one model slot and one Lean slot.

<details>
<summary>Totals for all 24 runs, credit estimates and measurement details</summary>

| Six runs per theorem | Time (s) | Tokens | Credits¹ | CPU (s) |
| --- | ---: | ---: | ---: | ---: |
| Small | 82.41 | 55,453 | 7.21 | 28.50 |
| Medium | 82.94 | 39,494 | 6.65 | 27.65 |
| Large | 130.67 | 43,017 | 11.12 | 29.09 |
| Extra large | 293.35 | 165,989 | 23.96 | 116.60 |
| **All 24 runs** | **589.37** | **303,953** | **48.94** | **201.84** |

Each theorem ran three times in each of two comparison studies. The budget per attempt was 420 seconds, 24 requests and 200,000 tokens. Time includes Tenon’s own checks. Independent verification took another 15.26 seconds across all 24 runs. CPU time and peak resident memory cover the sampled process tree. Host load, model latency and cache reuse varied across the development builds.

¹ [Standard credits](https://help.openai.com/en/articles/12642688-chatgpt-rate-card-for-plus-pro-and-business) are estimated from uncached input, cached input and output at 200, 10 and 1,000 credits per million tokens, respectively. These runs shared the account with other activity. To measure your Pro 20x allowance, compare [remaining usage](https://help.openai.com/en/articles/11369540-using-codex-with-your-chatgpt-plan) before and after an isolated run within one reset period. The token logs alone do not give a subscription percentage.

[Reproduce these numbers](docs/benchmarks/#reproduce-the-results) · [CPU and output counts](docs/benchmarks/resources.csv) · [Credit calculation](tenon_runtime/report.py#L122-L132)

</details>

**A full proof.** In the [three-dimensional Kakeya project](https://shealizon.github.io/Tenon-Panel/examples/kakeya/?opening=home&play=1&lang=en), Tenon verified four estimates for families of tubes and three dimension theorems in Lean. The project ran for 37 h 32 min, excluding pauses. You can [inspect a refuted lemma](https://github.com/Shealizon/Tenon-Panel/tree/main/examples/kakeya) or build the [standalone Lean project](https://github.com/Shealizon/Kakeya-Lean).

## Benchmark comparisons

### Archon and LeanFlow

Each framework attempted the same four theorems on three models, three times per model. I ran Tenon separately for each comparison. **Tenon used fewer tokens and finished sooner in every one of the 45 pairs where both systems passed.**

![Tenon passed 33 of 36 attempts against Archon's 27 and 34 of 36 against LeanFlow's 18. Time and tokens cover the 27 and 18 pairs that both systems passed.](docs/benchmarks/paired.svg)

Across the 27 matched passes with Archon, Tenon used **44.85% less time and 76.37% fewer tokens**. Across the 18 with LeanFlow, it used **77.18% less time and 93.44% fewer tokens**. Token counts include cached input. [See the paired results](docs/benchmarks/#paired-comparisons).

### Larger theorems

Twenty systems or components tackled a Pell recurrence and a list segmentation theorem three times each. Of the 13 that passed all six attempts, Tenon had the lowest **total time including independent verification** and the lowest **token count including cache reads**.

![Tenon completed six attempts in 159.21 seconds using 65,648 tokens. The chart shows all 13 entries that passed every attempt.](docs/benchmarks/large.svg)

### Multi-file proofs

On 8-, 48- and 64-file projects, Tenon completed **12 of 12** runs within budget and verified all 560 goals and 560 required dependencies. LeanFlow Research completed 0 of 12 under the same limits.

In a separate four-workspace test, changing when the root proof started raised full-project passes **from 0/12 to 12/12**. Intermediate proofs could still start early. The root waited until its direct dependencies were published.

[Full report](docs/benchmarks/) · [473 individual attempts](docs/benchmarks/results.csv) · [32 external projects and integration details](docs/benchmarks/entries.csv) · [Concurrency tests](docs/benchmarks/slots.csv)

## Quick setup

[Download the Windows kit, Apple silicon app or offline installer](https://github.com/Shealizon/Tenon-Panel/releases/tag/v0.23.0). Before upgrading, pause active work, close the old panel and back up the workspace. Keep the previous version for recovery.

**Install from PyPI.** Run these commands in a new, activated Python virtual environment to install both [Panel](https://pypi.org/project/tenon-panel/0.23.0/) and [Core](https://pypi.org/project/tenon-lean/0.23.0/). For the CLI alone, install `tenon-lean==0.23.0`.

```sh
python -m pip install "tenon-panel[core]==0.23.0"
tenon-panel
```

Run `tenon --version` to confirm the installed Core version.

Check your environment in Settings before verifying a proof. Verification requires Lean 4. Downloading a missing toolchain or Mathlib requires network access.

**With the panel.** On a Mac with Apple silicon, open **Tenon.app** in the desktop bundle. On macOS or Linux, you can launch the panel from the local wheels with [uv](https://docs.astral.sh/uv/getting-started/installation/). Run this in the extracted **0.23.0** directory.

```sh
uvx --offline --no-index --find-links ./wheels tenon-panel@0.23.0
```

The setup page checks Lean, lets you choose a model and saves defaults for new projects. [Tenon Panel](https://github.com/Shealizon/Tenon-Panel#installation) covers installation with uv and Homebrew. If both packages are installed in the same environment, run `tenon` to open the workspace. Run `tenon desktop --status` to retrieve its address.

**Windows 10/11 x64.** Install 64-bit Python 3.12 or newer. In the extracted desktop kit, open `Start.cmd` to launch the panel or `Check.cmd` for isolated checks. For Core alone, run `py -3 -m pip install tenon-lean==0.23.0` in PowerShell, then `tenon project list --json`. Install Lean for proof checking and Git for Mathlib. Core manages [system and session credentials](docs/Credentials.md).

**Core only.** For the example scripts below, use this source checkout on macOS or Linux. You need Git, Python 3.9+ and [Elan](https://github.com/leanprover/elan). Keep the virtual environment active while you work through the examples.

```sh
git clone https://github.com/Shealizon/Tenon.git
cd Tenon
python3 -m venv .venv
. .venv/bin/activate
python -m pip install .
elan toolchain install leanprover/lean4:v4.35.0
tenon --help
```

### Headless workspace

The core installation includes `tenon pilot` for chat, `tenon project` for commissions and run control, `tenon reference` for papers and `tenon preset` for Lean environments and audits. Use `graph`, `library` and `export` for dependency queries, source inspection and delivery. Tenon owns background work. You can close Panel and reconnect through the same data directory. See the [CLI](docs/CLI.md#独立工作区) and [Python Workspace](docs/API.md#本机工作区与角色会话) guides.

## Run a local example

Run the [included script](examples/compose.sh) from the `Tenon` directory. It creates the files and checks both proofs locally. No model connection is needed.

```sh
bash examples/compose.sh
```

The first line prints the working directory. Open `plan.json` there to see the goal and its dependency, then open `Demo/Demo.lean` to read the proofs. The first theorem swaps the two summands. The second applies the successor function to both sides of that equality.

```lean
theorem Demo.swap (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem Demo.result (a b : Nat) : (a + b) + 1 = (b + a) + 1 :=
  congrArg Nat.succ (Demo.swap a b)
```

The final summary should show `2/2`. Tenon checked both declarations and verified that `Demo.result` uses `Demo.swap`.

## Let the agents prove it

This time, give Tenon only the problem. Sign in to Codex for this Tenon workspace with `tenon connection login codex`, or set a default API connection with `tenon connection` or in [Tenon Panel](https://github.com/Shealizon/Tenon-Panel#model-setup).

**1. Save the question.** Create `problem.txt` in the `Tenon` directory and save this one line.

```text
Prove that (a + b) + 1 = (b + a) + 1 for all natural numbers a and b.
```

**2. Prepare the project.** Run this block in the same terminal. It reads the file, limits the project to 20 model requests, saves the run ID in `$id` and prints the status. Check that `state` is `paused`.

```sh
run=$(tenon start --problem "$(cat problem.txt)" --system-env basic \
  --max-turns 20 --paused --json) &&
id=$(printf '%s\n' "$run" | python -c 'import json, sys; print(json.load(sys.stdin)["id"])') &&
tenon status --run "$id" --json
```

**3. Start the proof.** Run `tenon doctor` to check your configuration. Once you are ready to use your model allowance, resume the run and wait for it to finish or pause.

```sh
tenon resume --run "$id" --wait
tenon delivery show --run "$id" --json
```

**4. Read the result.** Look for `"accepted": true` in the delivery record. If the run paused, `tenon status --run "$id"` shows why. To find the ID again later, run `tenon list`.

In [Tenon Panel 0.23.0](https://github.com/Shealizon/Tenon-Panel#check-the-results), open **Delivery → Axiom audit** to inspect the transitive axioms behind each result and export a JSON report. Lean verification is independent of the Owner’s delivery note.

| Next step | Command |
| --- | --- |
| Start from the bundled TeX paper | `tenon start --paper cases/logic.tex --system-env basic --paused` |
| Inspect the requested conclusions | `tenon scope show --run "$id"` |
| Review time, model usage and handoffs | `tenon review --run "$id"` |
| Inspect request usage, tool receipts and input revisions | `tenon review --responses --run "$id" --json` |
| Pause after the current step | `tenon pause --run "$id" --after-step --wait` |
| Save a checkpoint | `tenon checkpoint --run "$id"` |
| Restore a checkpoint as a new run | `tenon restore --run "$id"` |

Use `--environment` with the path to an existing Lake project in place of `--system-env basic`. Tenon prepares a separate copy. `TENON_HOME` or `--home` selects the run directory.

## FAQ

### Q: Why formalize a proof?

A: First and foremost, to check that it’s correct. Formalizing a mathematical proof in Lean amounts to writing out a rigorous proof in computer code. If the statement and hypotheses match the paper and Lean verifies the complete proof, the theorem holds under those hypotheses. Even papers in the best journals occasionally have minor errors, typos or missing hypotheses. Formalizing the argument means sorting these out. A referee might find it useful to check a proof this way. (With AI now so widely used in writing mathematics papers, I think the quality of the writing and the way the argument is presented matter just as much.)

Formalization can sometimes help generalize a result. Suppose, for instance, that a theorem was originally proved for real vector spaces. Going through the proof may reveal that it works just as well for complex vector spaces, or even vector spaces over an arbitrary field. That may lead to a more fundamental result.

Tenon also shows which lemmas a theorem actually uses. I find this quite helpful when I want to look something up or change part of a proof. When working through a course or a paper, following these dependencies in the panel and discussing the argument with the assistant can lead to a better understanding of the material.

### Q: Why not just ask the same AI model directly?

A: The reason is simple. On many tasks, Tenon is faster, has a higher success rate and uses fewer tokens. When I started the project, my aim was to outperform a single agent (which was allowed to start subagents). On some tasks, Tenon ended up outperforming a single agent by a wide margin. It also outperformed several similar agent architectures in comparative trials. It displays the dependencies between proofs as a directed acyclic graph (DAG). Project management and proof reuse help avoid repeating work.

### Q: How large a project can Tenon handle?

A: I used Tenon to formalize the proof of the three-dimensional Kakeya conjecture. My main reference was the [49-page streamlined proof by Guth, Wang and Zahl](https://arxiv.org/abs/2601.14411v2). Several key estimates come from two earlier papers by Wang and Zahl. The formalization also includes proofs of the results needed from those papers. [The run](https://shealizon.github.io/Tenon-Panel/examples/kakeya/?opening=home&play=1&lang=en) took 37 hours and 32 minutes, excluding pauses. Four estimates for families of tubes and three dimension results passed Lean’s checks. The published [main and supplementary Lean libraries](https://github.com/Shealizon/Kakeya-Lean/tree/0a7ddbf37d0f396c23ef3a04b94c9d6b361b4fb7) total 176,302 lines.

### Q: Can I use it for original mathematical research?

A: I think it has that potential. Halfway through writing a paper, I sometimes find myself thinking that the main theorem should follow if only I could get a certain estimate. There are really two questions here. Can I prove the estimate? And how strong an estimate do I actually need for the main theorem? In Tenon, some agents can work on the estimate while others assume it holds for the time being and carry on with the proof. For instance, a factor of $\log N$ that’s been hard to remove might be absorbed by a spare factor of $N^{-\delta}$ with $\delta>0$ later in the argument. In that case the bound I already have is enough.

Even if the main theorem is still out of reach, a rigorous reduction to one or two precise lemmas is progress in its own right. It’s easy enough to write “It suffices to prove the following lemma” in a draft. Sometimes it takes another fifteen pages to justify the word “suffices.”

### Q: Do I have to prove everything from first principles every time?

A: For a complete proof, the first time around, yes. A proof can rely on many elementary results, and Lean needs proofs of those as well. Taking even one false lemma for granted can lead to a completely wrong conclusion. How far back I need to go depends a good deal on what’s already in the libraries for that field. I can cite a theorem from Mathlib directly. But there are still gaps in Lean’s libraries in many areas, so even a simple theorem may take quite a bit of groundwork.

Tenon lets me collect results into a preset and use them in later projects in the same field without writing the Lean proofs again. For instance, I can use the [volume estimate for families of tubes](https://github.com/Shealizon/Kakeya-Lean/blob/0a7ddbf37d0f396c23ef3a04b94c9d6b361b4fb7/KakeyaTest.lean#L27-L36) from the Kakeya project on its own. The longer I work in one area, the more results I have to draw on, which often simplifies later proofs. In that sense, a preset is an asset that grows more useful as I add to it.

Sometimes I’m only interested in how the main results of a paper depend on one another. In principle, I can ask Tenon to take a few elementary theorems as given and check whether the remaining conclusions follow from them. There’s no standard procedure for this yet. I may add explicit support for it in a future version.

## Architecture and agent APIs

The Owner identifies the requested results. Managers choose proof routes and split goals. Provers submit Lean candidates, and the Doctor inspects stalled branches. The same graph tells the scheduler which branches can run and tells the verifier which declarations must be used.

| Component | Responsibility |
| --- | --- |
| [Plan](tenon/plan.py) | Track goals, shared dependencies and how to combine their proofs |
| [Scheduler](tenon_runtime/runtime.py) and [sessions](tenon_runtime/session.py) | Assign tasks, enforce role permissions and allocate model and Lean slots |
| [Proof workspace](tenon_runtime/proof.py) | Maintain drafts, check candidates and test downstream calls in Lake |
| [Kernel checks](tenon/kernel_gate.py) and [Lean probe](tenon/Probe.lean) | Check declarations, transitive axioms and references in proof terms |
| [State](tenon_runtime/state.py) and [delivery](tenon_runtime/workspace.py) | Store events in SQLite and export verified source |

Use the [CLI reference](docs/CLI.md) for automation or the [Agent API](docs/API.md) for `tenon call` and Python `Session` examples. Both guides are in Chinese. These commands return the full tool catalog, the tools available to the current role and the delivery record, respectively.

```sh
tenon tools --all --json
tenon tools --run "$id" --json
tenon delivery show --run "$id" --json
```

<details>
<summary>Build and test the Python package</summary>

```sh
python -m pip install build ruff
python -m build
ruff check .
ruff format --check .
python -m unittest discover -s tests
```

[pyproject.toml](pyproject.toml) defines the commands and bundled Lean helpers. [MANIFEST.in](MANIFEST.in) includes the examples, test suite and benchmark data in the source distribution. The core uses the Python standard library. PDF extraction uses PDFKit on macOS and `pdftotext` on Linux and Windows.

On macOS, saved API connections use a dedicated Keychain client. The desktop bundle includes it. The standalone core builds it on first use with Xcode Command Line Tools. See [Keychain authorization](docs/CLI.md#macos-钥匙串).

</details>

[Apache License 2.0](LICENSE) · [Tenon repositories](https://github.com/stars/Shealizon/lists/tenon)
