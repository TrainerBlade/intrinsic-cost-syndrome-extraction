"""Check the Pauli-frame example for C3, Sec. VII C, with integer amplitudes.

Use three nearest-neighbor Bell pairs and two simultaneous Bell measurements.
The remaining halves couple to the two data qubits through CZ and are read
in X. The ideal instrument measures ZZ. No quantum gate uses any outcome.
This example tests one step of the light-cone argument, not the code-distance
hypothesis of Theorem 38. Run with python3 check_frame.py.
"""
from itertools import product

BITS = (0, 1)
BASIS = tuple(product(BITS, repeat=2))
# Omit 1/sqrt(2) from three Bell kets, two Bell bras and two X bras.
DENOMINATOR = 2**7  # square of the common amplitude denominator


def branch(p, q, r, h, u, v):
    """Return the four diagonal entries in order 00, 01, 10, 11.

    The Bell bras are proportional to sum_x (-1)^(q*x) <x,x xor p|
    and its counterpart for r,h. Here x,y,z label the three dimers.
    """
    amplitudes = []
    for i, j in BASIS:
        total = 0
        for x, y, z in product(BITS, repeat=3):
            if (x ^ y) != p or (y ^ z) != r:
                continue
            phase = q*x + h*y + i*x + j*z + u*x + v*z
            total += (-1)**phase
        amplitudes.append(total)
    return amplitudes


def check():
    raw = framed = 0
    weights = [0]*4
    counts = [[0]*2 for _ in BITS]
    for outcomes in product(BITS, repeat=6):
        p, q, r, h, u, v = outcomes
        a, s = p ^ r, u ^ v ^ q ^ h
        diag = branch(*outcomes)
        target = [(-1)**(a*j) * ((i ^ j) == s) for i, j in BASIS]
        # Each branch equals plus or minus Z_B^a Pi_s / sqrt(32).
        assert diag in ([2*x for x in target], [-2*x for x in target])
        counts[a][s] += 1
        for i, value in enumerate(diag):
            weights[i] += value**2
        # XX interchanges each basis vector with its bitwise complement.
        # On |++>, the common probability denominator is 4*DENOMINATOR.
        xx = sum(x*y for x, y in zip(diag, reversed(diag)))
        raw += xx
        framed += (-1)**a * xx
    assert counts == [[16, 16], [16, 16]]
    assert weights == [DENOMINATOR]*4
    assert raw == 0 and framed == 4*DENOMINATOR
    print("64 branches verified. On |++>, raw <XX> = 0, frame-adjusted <XX> = 1.")


if __name__ == "__main__":
    check()
