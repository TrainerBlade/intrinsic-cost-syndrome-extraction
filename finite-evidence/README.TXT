The Intrinsic Cost of Quantum Syndrome Extraction
Chia-Tung Chu and Liang Jiang

Description
The file supplemental-material.pdf gives the check matrices and circuits
in Sections S1 to S4, including Lemma S1 and Table S1. The accompanying
guide supplement-guide.pdf explains how to reproduce the calculations.
The archive finite-evidence.zip contains matrices, data placements,
gate schedules, certificates and verification programs. It covers the
15 circuits in Table S1, the exclusion of three interaction layers on
the 17-, 31- and 49-site layouts, the grid and Bell pair calculations,
and the enumeration of stabilizers supported on the first four blocks
of the 150-qubit mitten code. Both the 19- and the 37-qubit color codes
have six CNOT layers. The original twelve-layer schedules are included.
The 45-qubit hypergraph product code uses six CNOT layers on its Tanner
graph. FarLab previously achieved six layers with another schedule.
See README.md for the optional comparison. The earlier seven-layer
product schedule remains available.

Installation and verification
Extract the ZIP into an empty directory. In finite-evidence/, follow README.md
to verify SHA256.json and run the checks. The file circuits/THIRD_PARTY.md
records credits, licenses and modifications. The ZIP contains UTF-8 text,
JSON, NumPy .npy and Matrix Market files.

Run python -B check_depth.py with Python 3.11 or later for the cut bounds
and comparison circuits. This step uses only the Python standard library.
For the four-layer lower bounds with arbitrary two-qubit instruments, run
check_circuits.py. It includes verify_three.cpp (17 sites), transfer_check.py
(31 and 49 sites) and verify_strips.cpp (all rectangles with shorter side
three or four). Appendix F covers both sides of length at least five
analytically. The same command runs check_hgp45.py to reconstruct and
verify the six-layer Tanner circuit.
The complete replay uses NumPy 2.3.5, Stim 1.16.0, POSIX resource accounting
and a C++17 compiler with the Clang or GCC popcount builtins. The December 23
replay used CPython 3.14.10 and Apple Clang on macOS arm64. All checks
run offline after setup.
