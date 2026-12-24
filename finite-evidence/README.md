# Reproduce the finite examples

Supplemental Material for *The Intrinsic Cost of Quantum Syndrome Extraction* by Chia-Tung Chu and Liang Jiang.

This supplement contains the binary check matrices, fixed data placements, saved physical schedules, signed syndrome maps, weighted-cut certificates, and reference implementations used for the finite examples. Sections S1 to S4 and Table S1 accompany the article. Commands below run from this directory after extraction.

For a quick check of the static depth bounds, run `python -B check_depth.py` with Python 3.11 or later. It uses only the standard library. The two bounds printed for each row apply to arbitrary two-qubit instruments and to the restricted gate set, respectively. The rank-two restriction requires every two-site Kraus operator to have operator Schmidt rank at most two. CNOT, CZ and a projective measurement of a two-qubit Pauli operator meet this condition. Both bounds count layers containing a two-qubit operation. To see why three layers fail even with arbitrary operations, use the C++ test on 17 sites and the Python test on 31 and 49 sites. The program `verify_strips.cpp` covers every rectangle with shorter side three or four. All these tests run inside `check_circuits.py`.

Use Python 3.11 or later, NumPy and Stim for the complete replay. The December 23 replay used CPython 3.14.10, NumPy 2.3.5, Stim 1.16.0, and Apple Clang on macOS arm64. The circuit replay uses POSIX resource accounting. A compatibility branch skips macOS thermal telemetry on other POSIX systems. The packet was exercised on macOS. A C++ compiler with the GCC/Clang popcount builtins is required for the exhaustive finger enumeration. Use normal Python with assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install numpy==2.3.5 stim==1.16.0
python -B -c 'import hashlib,json,pathlib; x=json.load(open("SHA256.json")); assert all(hashlib.sha256(pathlib.Path(k).read_bytes()).hexdigest()==v for k,v in x.items()); print(len(x),"file hashes verified")'
python -B check_depth.py
python -I -S -B transfer_check.py
python -B verify_comb.py --archive circuits/published-circuit-study/results
python -B check_fixtures.py
python -B check_cuts.py
python -B audit/seven-upgrades-2026-09-29/02-gross-tightness/check_certificate.py
python -B check_provenance.py
python -B check_circuits.py
python -B circuits/published-circuit-study/six_layer_flows.py
python -B numerics/chi_table.py
c++ -O3 -std=c++17 mitten/enumerate_finger.cpp -o finger-check
./finger-check < mitten/finger-150-bases.txt > finger-observed.txt
diff -u mitten/finger-150-enumeration.txt finger-observed.txt
```

All scientific checks run offline once the dependencies are installed. The full balanced search writes a new timing-stamped `numerics/results.json`; check the original file manifest before running. The circuit verification writes to an automatically cleaned temporary working copy.

To regenerate the two six-layer color-code schedules from their matrices, run the following commands from the same directory with CPython 3.14. Compare the parsed JSON arrays of gates, since the saved files use different whitespace. Each list starts with preparation and ends with readout.

```sh
study=circuits/published-circuit-study
python -B "$study/six_layer_search.py" "$study/results/color19/definition.json" color19-replay.json 1
python -B "$study/six_layer_search.py" "$study/results/color37/definition.json" color37-replay.json 13 40000000
python -B - <<'CHECK'
import json
from pathlib import Path
for case in ("color19", "color37"):
    replay = Path(case + "-replay.json")
    saved = Path("circuits/published-circuit-study/results") / case / "six-layer-schedule.json"
    assert json.loads(replay.read_text()) == json.loads(saved.read_text())
    print(case, "gate list reproduced")
CHECK
```

| Manuscript evidence | What each command checks |
|---|---|
| Explicit depth certificates | `check_depth.py` reconstructs the rows, site coordinates and graph edges. It recomputes binary ranks, proves that the cuts use disjoint edge sets covered by the stated sites, and checks the complete CNOT map between native preparation and readout. It rejects duplicated boundaries, missing sites and reversed CNOTs. |
| Rectangular patches and terminal operations | `verify_comb.py` checks the row cuts and four CNOT matchings on rectangles through 14 by 14 and larger odd squares through 41 by 41. It tests 80 contractions of native gates and Pauli projectors and compares both archived rotated grids. |
| Three-layer obstruction at distance three | `verify_three.cpp` enumerates 361 maximal matchings of the 17-site grid. Its 630 unequal input/output cuts exclude all 47,045,881 ordered triples. The 255 equal cuts leave 104 triples, all excluded by eight extra cuts. |
| Three-layer obstruction at distances four and five | `transfer_check.py` tests the necessary rank inequalities at one or two middle vertices, including idle contacts and logical pairs. The 31-site case has 1,231 choices and 3,933 recursive calls. On 49 sites there are 2,001 choices and nine calls. Neither case admits a compatible cover. On 17 sites the same local tests admit a pattern (641 choices, 316 calls). |
| General-square and hard-Bell-budget corollaries | `check_fixtures.py` tests 12 code/budget settings, verifies channel Kraus/Choi blocks and the positive residual for the exhibited simulator, and enumerates all 15,120 labeled placements of the five-qubit code on nine sites. It checks that the row-major sweep has at most four crossing edges and a peak interior-prefix demand of at least four. The general LOCC converse and asymptotic scaling rely on the manuscript proofs. |
| Three circuits for four codes | `check_cuts.py` counts remote incidences with each check ancilla on a side containing at least half its support (either side in a tie), counts listed crossing checks and evaluates the GF(2) rank formula from both CSS sectors. It uses the stated straight-line, half-torus and thumb cuts. The four triples are (22,11,11), (144,72,60), (288,144,132) and (360,120,60). Tied rows in the X/Z sectors number 5/6, 12/12, 24/24 and 0/0, respectively. On each BB half-torus the verifier compares the row-coordinate placement with the per-row minimum. |
| Eight Mitten thumb cuts and weight 28 | The same script verifies the pinned source hash of every matrix, the restricted ranks, row weights and thumb incidences at all eight sizes. It checks that each saved 30-vector basis spans the full finger-supported sector of the 150-qubit code. The C++ reader enumerates every nonzero basis combination in each sector. Both minimum weights are 28 across 1,073,741,823 words per sector. |
| Gross half-torus | The independent standard-library checker tests the split ranks, row-selection pivots, all listed syndrome reconstructions, controlled-Pauli layers and the distinct balanced witness of cost 56. The natural-cut value is 60. |
| Source inputs and circuit provenance | `check_provenance.py` checks the two BB circuits against the directed gates of Table 5 in Bravyi et al., regenerates the HGP and LP circuits, both QT alternating baselines, the Steane and color examples, and the BB proxy circuit. It rechecks the Stim CNOT layers and separately maps the bus gadget terminals and physical readout records to the chosen syndrome rows. |
| Twelve codes on fifteen hardware graphs | `check_circuits.py` replays the saved programs, rechecks the reference-input instrument certificate and the physical two-qubit schedule, and verifies the rational weighted-cut certificate against the graph. It compiles and runs the 17-site C++ check in temporary storage, compares the local test geometry with an independent path construction at all three sizes, runs the 31- and 49-site exclusions, checks that every edge meets an ancillary site, accounts for the first and last two-qubit layers, and uses the four explicit certificates where available. It compares all six numerical columns with the article. For the adaptive bus grids, the reader checks the full physical expansion and gadget identities, samples direct physical trajectories on large gadgets, and exhausts the tiny gadget controls. For QT144 it verifies the selected matching schedule. The seeded hardware-cut search visits additional sites in index order and includes each only if more than half its neighbors are already inside; ties stay outside before complement canonicalization. |
| Six-layer color-code schedules | We constructed the six-layer schedules of the 19- and 37-qubit color codes independently in the scheduling model of Zhang et al., who report six layers for both codes. `six_layer_search.py` regenerates them from seeds 1 and 13. `six_layer_flows.py` checks with Stim flows that each given check is returned by its own record and preserved, that X^n and Z^n are preserved, and that exchanging two CNOT layers is rejected. `check_circuits.py` certifies the same schedules with the reference-input instrument check. The twelve-layer schedules remain as reproducible baselines in `source-schedule.json`: `check_provenance.py` regenerates them, and `readback.py` certifies them in every run of `check_circuits.py`. |
| Surface distance and balanced search | `numerics/chi_table.py` reconstructs matrices, exercises independent rank routines, checks the surface distance by boundary paths, repeats the seeded annealing and records witnesses. Use `--quick` to skip annealing. For two-gross the natural cut yields 132 and the best annealing run yields 136. For Mitten the 60/90 two-block and the 30/120 thumb cuts are different. The balanced searches supply upper bounds on minima. |

## Checks added on December 23

Run python -B check_hgp45.py for the 45-qubit Tanner circuit. The two strings number the layers in the order of the check supports in Sec. S4. The test constructs the matrices by Kronecker products, checks every overlap, compares all 126 signed stabilizers with a controlled-Pauli reference and rejects a transposition of the first two layers. The seven-layer product circuit remains in source-schedule.json. Table S1 uses six-layer-schedule.json. The grid needs at least seven two-qubit layers even for arbitrary operations. This separates the specified layouts only for the 45-qubit example in the unrestricted model.

Run c++ -O3 -std=c++17 verify_strips.cpp -o strips and then ./strips for the finite strip tests in Appendix F. Each search retains all check triples, including repeated data qubits and idle entries. At a partial assignment it upper bounds each cut by allowing every remaining check to maximize its contribution separately. A failed test can move earlier in the list. This changes only the speed. The counts after the colon give the number of recursive calls at each depth. With equal sets only, the first control must admit a schedule. Every full test must end in zero. The first three data columns for height three and the first two for height four determine the tests independently of the remaining width. The program also handles the separate 3 by 3 boundary case.

[FarLab's earlier contribution](https://github.com/unitaryfoundation/qldpc-challenge/tree/4ec668612e74649dfe023d452e537764ba2b389f/circuits/45-9-3) to [QEC Challenge](https://qecchallenge.com/codes/45-9-3.html) already achieves six two-qubit layers per round. The time labels in Sec. S4 describe a different schedule. The comparison with the seven-layer lower bound uses only the existence of a six-layer circuit.

An optional independent check uses the public repository at revision `4ec668612e74649dfe023d452e537764ba2b389f`. Place [45-9-3.json](https://github.com/unitaryfoundation/qldpc-challenge/blob/4ec668612e74649dfe023d452e537764ba2b389f/codes/45-9-3.json), [memory_x.stim](https://github.com/unitaryfoundation/qldpc-challenge/blob/4ec668612e74649dfe023d452e537764ba2b389f/circuits/45-9-3/memory_x.stim) and [memory_z.stim](https://github.com/unitaryfoundation/qldpc-challenge/blob/4ec668612e74649dfe023d452e537764ba2b389f/circuits/45-9-3/memory_z.stim) in one directory with their original names and bytes. Run `python -B check_farlab.py PATH_TO_DIRECTORY`. The test verifies the files, maps each six-valued index by (0,2,5,3,4,1) in image order, and compares all check supports and directed incidences. With the noise removed and the outer memory boundaries omitted, the six matching sizes are 22, 28, 32, 28, 27 and 25. Each of three rounds in each basis gives the ideal signed reference state. The external files are unnecessary for the offline replay of our own witness.

## Reading the depth comparisons

Table S1 lists verified circuits for fixed graphs and placements. Its twelve- and fifteen-layer quantum Tanner schedules are local examples. [Nguyen, Rimbach-Russ and Bosco, Table S2](https://arxiv.org/pdf/2608.19917v2#page=20) report six and ten CNOT layers for the same code parameters. This archive checks the two schedules used in Table S1. The 144-qubit search record covers four orderings with twelve seeds each. It includes the selected gate list and the trial results, without a rerun of the heuristic.

On the two routing grids, the lower bound of eleven applies to layers containing two-qubit operations of operator Schmidt rank at most two on every branch. Section IV C uses the last-layer lemma for CNOT, CZ and individual two-qubit Pauli measurements. With each ancilla prepared in a counted layer before its first interaction, these grids require at least thirteen total layers. The general bound of seven counts only interaction layers.

For the rotated grids, both cuts contain the first data row and all checks touching it. Put the even columns of the second row on one side of the first cut and the odd columns on that side of the second. The two boundaries use distinct edges incident to the second row. At distances three and five the restricted ratios are 10/3 and 18/5. Rounding up gives four two-qubit layers in each case. The four CNOT layers attain this minimum. Including native preparation and readout gives a six-layer circuit.

For the 17-site grid the unrestricted lower bound rises from three to four when the cuts may separate different sets of inputs and outputs. The archived qubits are in row-major order, starting at zero. The X masks are 3, 54, 216 and 384, the Z masks are 27, 36, 72 and 432, and a logical X and Z have masks 73 and 7. The Python checker verifies these masks against the stored definition. The C++ program uses the same masks, and exits with a failure if any count changes. To run this step separately, use

```sh
c++ -std=c++17 -O3 verify_three.cpp -o verify_three
./verify_three
```

On 31 and 49 sites, run `python -I -S -B transfer_check.py`. Each candidate middle vertex has wires to its incident input and output terminals. Two vertices that share a terminal must together support at least one stabilizer on their terminals. The program checks the full necessary rank inequality, counting repeated wires and terminals of degree one. It computes the supported dimension using both copies of the checks and both paired logical operators. Keeping the logical pairs matters at distance four, where four terminals on one copy can support a logical operator.

The search covers each data slot and ancilla exactly once, with explicit idle options. Its infeasibility rules out three interaction layers. At distance three the local conditions alone permit a pattern, which is why the larger cuts in `verify_three.cpp` are needed. The 31-site case is a separate certificate. The two archived surface circuits have 17 and 49 sites. The proof in Appendix F covers all rotated rectangles with both sides at least five. Together these results give an unrestricted minimum of four interaction layers on every square of side at least three.

For the hypergraph products, use the zero-based bus coordinates and their attached leaves. Include both vertices of each pair with coordinate sum at most L−2, then at most L−1, where L is six or seven. Add the L singleton data leaves on the diagonal of sum L−1 as separate cuts. The two bus ratios are 60/6 and 74/7. For L = 6, capacity ten would saturate every cut and every diagonal bus site. Flipping the leaf and bus at (0,5) in each triangular cut would force outward and inward charges to differ by one and sum to eight. No two integers can do this. Thus the restricted lower bound is 11 two-qubit layers in both examples. It exceeds the corresponding Tanner circuits' **total** depths of 8 and 10. The comparison fixes the labeled data and checks. The two layouts have different edges and site counts.

Every hardware edge in these 15 examples touches an ancilla site. On a fixed refined branch, contracting the product input and final local effect at such an endpoint leaves zero crossing charge for a lone two-qubit layer. With two or more such layers, the first and last each allow one unit of charge per occupied site. Each interior layer allows two in the general model and one under the gate restriction. The static certificates give general lower bounds of three on the two surface grids and seven on the two bus grids. The exclusions above raise both surface bounds to four. The parity argument at capacity ten also applies to six general layers on the 45-qubit bus grid.

In `circuits/published-circuit-study/results/`, each `cut-certificate.json` records the original finite search. For the four improved rows `check_depth.py` constructs the extra cuts from the geometry. The file `comparison.json` in the parent directory identifies the source of each ratio. The field `rank2_ratio` precedes integrality and the additional parity test. The lower-bound fields include these steps, the endpoint correction and the separate three-layer exclusions on 17 and 49 sites. To verify the schedules separately, the readback program uses coherent stabilizer checks. These comparisons concern one noiseless round.

## Data and attribution

The main-table matrices and matrix provenance are under `numerics/data/`. Source hashes and URLs for the eight Mitten pairs are under `mitten/matrix-provenance.json`. The full circuit graphs, cut witnesses and selected schedules are under `circuits/published-circuit-study/results/`. The register in `circuits/source-register.md` identifies the underlying literature, seeds, and origin of each schedule. Licenses, pinned source links and changes to third-party data are in `circuits/THIRD_PARTY.md`. `run-observations.txt` records the local rerun.

The numerical checker reconstructs the surface and BB matrices and compares every entry with the supplied arrays. A repeated-monomial test on a small torus checks cancellation over GF(2). The circuit readback verifies the saved schedules. Searching for globally optimal schedules, validating physical logical error rates, and independently estimating the quoted BB and Mitten distances are separate tasks. Bhardwaj et al., Table 1, give upper bounds for the three largest Mitten instances, d ≤ 20 at n = 630, d ≤ 22 at n = 780 and d ≤ 24 at n = 975. The matrix directory names reproduce the upstream identifiers. [Table 1](https://arxiv.org/html/2607.28795v2#S3.T1)
