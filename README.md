# The Intrinsic Cost of Quantum Syndrome Extraction

**Chia-Tung Chu and Liang Jiang** · [Preprint](https://arxiv.org/abs/2609.39705) · [Table S1 as CSV](checks/table-s1.csv) · [Evidence release](https://github.com/TrainerBlade/intrinsic-cost-syndrome-extraction/releases/tag/arxiv-v3)

This repository accompanies [arXiv v3](https://arxiv.org/abs/2609.39705v3) with [Lean 4 proofs](lean/) and reproducible finite calculations. The tag `arxiv-v3` identifies the evidence snapshot for that revision. The release asset [finite-evidence.zip](https://github.com/TrainerBlade/intrinsic-cost-syndrome-extraction/releases/download/arxiv-v3/finite-evidence.zip) is the ancillary archive. Its SHA-256 is `a51b1c89343e7cd9401d1c6c13107e6ae3bb1247bdf835de583c7b8d49bef9e9`.

The directory [finite-evidence/](finite-evidence/) contains the same 170 files, including the manifest of 169 file hashes. The repository also provides [independent checks](checks/) and a [replay script](reproduce.py). To get those, clone the repository or use the source archive for the tag.

## Check a proof

The [proof map](lean/RESULTS.md) links the six numbered definitions and 33 numbered results to Lean source. Start with [Theorem 9](lean/RESULTS.md#t09) for the cost across a cut, or [Theorem 25](lean/RESULTS.md#t25) for square grids. The [replay guide](lean/README.md) covers the pinned build, axiom audit and kernel checks. The proof project runs separately from the finite calculations below.

[Theorem 22](lean/RESULTS.md#t22) applies to each qualifying quantum Tanner construction. [Appendix D’s family existence claim](lean/RESULTS.md#x22) remains open in Lean. The grid theorem uses other hypotheses and does not require that construction.

## Start with a two-qubit depth comparison

Run this from a terminal with Git and Python 3.11 or later.

```sh
git clone --branch arxiv-v3 --depth 1 https://github.com/TrainerBlade/intrinsic-cost-syndrome-extraction.git
cd intrinsic-cost-syndrome-extraction
python3 -B reproduce.py
```

The quick check uses the Python standard library. It checks the manifest, compares all 15 rows of Table S1 against the replay targets, and verifies four cut certificates and four CNOT schedules. It also checks all 64 records of a Pauli-frame example.

Look for `hgp45-grid`. For the 45-qubit hypergraph product code, a circuit on the 81-site Tanner graph uses six two-qubit layers. The specified placement on a 162-site grid with attached qubits requires at least seven, even with arbitrary two-qubit operations. Here the six is an upper bound. [FarLab](https://github.com/unitaryfoundation/qldpc-challenge/tree/4ec668612e74649dfe023d452e537764ba2b389f/circuits/45-9-3) previously achieved six layers with a different schedule. The [comparison instructions](finite-evidence/README.md#checks-added-on-december-23) give the three pinned inputs for that optional cross-check.

## Reproduce the calculations

Use a POSIX system with a C++17 compiler available as `c++` (Clang or GCC). We tested the following commands with CPython 3.14 on macOS. Keep Python assertions enabled. After dependency installation these commands run offline, in temporary directories.

```sh
python3.14 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B reproduce.py --full
```

The full run replays all 15 circuits and their certificates. An independent Stim program checks 2,390 observables against the physical gate schedules and tests deliberate readout and coherence errors. The run also enumerates the Mitten finger stabilizers and repeats the seeded balanced-cut search. Only runtime and Python and NumPy version metadata are excluded from the search comparison. A successful run ends with `PASS: all requested checks completed.`

Two more calculations can run separately or together with `--full`.

```sh
python -B reproduce.py --colors     # regenerate the two six-layer color-code schedules
python -B reproduce.py --distances  # enumerate logical supports in seven CSS codes
```

For the independent SAT check of the local conditions in Appendix F, use a separate environment.

```sh
python3.13 -m venv .venv-sat
.venv-sat/bin/python -m pip install python-sat==1.9.dev27
.venv-sat/bin/python -B checks/verify-local-cuts.py
```

The local conditions admit a pattern at side three and rule out sides four and five. The stronger test on 17 sites excludes the remaining possibility at side three.

## Find the evidence for a claim

| Question | Data and program | What to check |
|---|---|---|
| How much entanglement crosses a cut? | [Matrices](finite-evidence/numerics/data/), [cut calculations](finite-evidence/check_cuts.py), [Gross certificate](finite-evidence/audit/seven-upgrades-2026-09-29/02-gross-tightness/check_certificate.py) | The Gross half-torus has cost 60. Another balanced cut has cost 56. |
| Which circuits realize the depths in Table S1? | [15 layouts and schedules](finite-evidence/circuits/published-circuit-study/results/), [replay](finite-evidence/check_circuits.py), [independent verifier](checks/verify_physical_schedules.py) | Compare the CNOT, two-qubit and total layer counts, then check the instrument on a reference input. |
| Why do three layers fail on the rotated patch? | [17 sites](finite-evidence/verify_three.cpp), [31 and 49 sites](finite-evidence/transfer_check.py), [strips](finite-evidence/verify_strips.cpp) | The finite tests cover both colorings for short sides three and four. The paper supplies the general argument and explains the reduction to finite tests. |
| How do the fixed layouts compare? | [Cut witnesses](finite-evidence/check_depth.py), [45-qubit schedule](finite-evidence/check_hgp45.py), [binary map](checks/six_layers_45.py) | Distinguish arbitrary operations from operators of Schmidt rank at most two. |
| Which checks concern the annular construction? | [Explicit instances](checks/verify_annular_rate.py), [packing and projectors](checks/check_protocols_annuli.py) | Check distances, expansion, locality, syndrome recovery and packing on finite instances. |
| What happens with limited Bell pairs or a Pauli frame? | [Resource tests](finite-evidence/check_fixtures.py), [small instruments](checks/check_operational.py), [Pauli frame](checks/check_frame.py) | On the two-qubit example the raw XX expectation is zero. Correcting the signs with the record gives one. |
| What underlies the grid results? | [Compiler checks](checks/uniform-grid-checks.py), [locality checks](checks/check_locality.py) | Check remote CNOTs, signed projectors, tilings and small stabilizer spaces. See also the [formal grid results](lean/RESULTS.md#t25). |

The finite tests establish the stated instances under the ideal circuit model. A heuristic cut search produces witnesses and does not certify a global minimum. No noise threshold or fault-tolerant circuit distance follows from the schedule checks.

## Sources and reuse

The [archive guide](finite-evidence/README.md) lists individual commands, expected results and input conventions. Its references to the article and supplemental PDFs refer to the companion paper. The [source register](finite-evidence/circuits/source-register.md), [third-party notices](finite-evidence/circuits/THIRD_PARTY.md) and [Mitten provenance](finite-evidence/mitten/matrix-provenance.json) identify the source versions, transformations and applicable licenses. Please retain those notices when redistributing covered material.
