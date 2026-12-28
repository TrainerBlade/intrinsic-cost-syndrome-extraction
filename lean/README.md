# The Intrinsic Cost of Quantum Syndrome Extraction in Lean 4

[Chia-Tung Chu and Liang Jiang, arXiv v3](https://arxiv.org/abs/2609.39705v3) · [Find a proof](RESULTS.md) · [All registered declarations](DECLARATIONS.md) · [Finite calculations](../README.md)

The project formalizes the six numbered definitions and proves the 33 numbered mathematical results under their stated hypotheses. This count includes Lemma S1 in the supplement. The proof map gives the exact Lean entry points and notes about their interpretation. The comparison between a paper statement and its formal translation still needs human judgment.

**Open in Lean.** Theorem 22 applies to each qualifying quantum Tanner construction. The existence of the specified Ramanujan generators for every required index in Appendix D remains an external mathematical input. See [X22](RESULTS.md#x22) for the precise problem and the reductions available here. Theorem 25 does not require this input.

## Replay the proofs

Use a clean checkout with Git, a C compiler, Python 3.11 or newer and [Elan](https://github.com/leanprover/elan). Run these commands from `lean/`. The first run needs network access to fetch Lean, the nine packages in [the lockfile](lake-manifest.json) and the Mathlib cache. Allow room for the toolchain and several gigabytes of dependencies. The Python tools here use the standard library.

```sh
cd lean  # from the repository root
lake exe cache get
python3 tools/replay.py
python3 tools/catalog.py --check
```

The toolchain is [Lean 4.33.1](lean-toolchain). Mathlib is pinned to [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Keep the lockfile as supplied. The default is two kernel processes. On a memory-limited machine try `LEAN_NUM_THREADS=2 python3 tools/replay.py --jobs 1`. To inspect one statement interactively, open its source link in the [proof map](RESULTS.md) and follow the local imports.

A successful replay prints `FULL CHECK PASSED` and writes a fresh `verification/PASS.txt` containing SHA-256 hashes for 294 Lean sources and five project inputs. The separate catalog command compares the published index with locations read from the built Lean environment. Running `python3 tools/replay.py --quick` skips the negative controls and kernel replay. A quick run replaces the local receipt.

## What gets checked

1. Verify the 44 upstream file digests and regenerate five linked modules in memory for comparison. Scan every compiled project source for forbidden tokens.
2. Build `C3` and check each dependency's revision and tracked files. Confirm that importing `C3` reaches all 294 project modules.
3. Traverse project declarations and their dependencies, reject unsafe project declarations, and check the axiom reports for [the baseline](tools/baseline.txt) and [result registry](work/results.tsv). The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. This does not discharge the hypotheses written in a theorem's type.
4. Verify that removing a distance assumption breaks the test proof and that a proof hole is rejected by the source and axiom checks. The negative controls and the original unfilled platform templates have a `.lean.txt` suffix and are excluded from the library.
5. Run `leanchecker` on each of the 291 leaf modules. The other three modules only aggregate imports. For details see the local logs in `verification/`, including `declarations.log` and `kernel.log`.

### Alternative for slow filesystems

`python3 tools/replay.py --grouped` runs the same build, source scan, dependency audit and negative controls. It then uses Lean’s kernel replay interface to rebuild the project constants together against a fresh Mathlib import. This reduces repeated imports on systems where the per-module checker is slow. It omits generated partial auxiliaries, checks that the retained declarations depend only on the rebuilt set or Mathlib, and looks up every registered declaration in the rebuilt environment. See [the grouped verifier](tools/ReplayProject.lean.txt) and the local `verification/grouped.log`. This distinct mode writes `GROUPED CHECK PASSED` to the receipt.

The exact counts refer to this snapshot. The finite programs, distance calculations and empirical searches have [separate instructions](../README.md#reproduce-the-calculations). Platform review and acceptance on [Prove2Me](https://prove2.me/missions/The_Intrinsic_Cost_of_Quantum_Syndrome_Extraction) are tracked separately from this replay.

## Provenance and reuse

Iris Ye supplied the original Prove2Me definitions and theorem statements. @wurtle contributed the twelve upstream proofs. We adapted those components from [Formalpedia](https://github.com/prove2me/formalpedia/tree/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a). AI assistants, including OpenAI tools and Claude Code, helped develop, check and document the formalization.

See [NOTICE](NOTICE) for authorship, modifications and license boundaries. The [Apache 2.0 license](LICENSE) covers new original code here. Earlier single-cut contributions retain [MIT terms](ref/single-cut/LICENSE-MIT.txt) for the authors' original code and [Apache 2.0 terms](upstream/LICENSE-Apache-2.0.txt) for Formalpedia material. The historical notices for the [single-cut](ref/single-cut/NOTICE.txt) and [grid](ref/grid/NOTICE) projects describe their earlier distributions.
