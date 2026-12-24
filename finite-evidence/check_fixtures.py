"""Small deterministic syndrome-instrument and nearest-neighbor grid checks (NumPy)."""

from itertools import permutations, product
from math import ceil, log2, sqrt

import numpy as np


PAULI = {
    "I": np.eye(2),
    "X": np.array([[0, 1], [1, 0]]),
    "Y": np.array([[0, -1j], [1j, 0]]),
    "Z": np.diag([1, -1]),
}
TOL = 1e-10


def tensor(word):
    op = np.array([[1]])
    for letter in word:
        op = np.kron(op, PAULI[letter])
    return op


def signed(check):
    return (1 if check[0] == "+" else -1) * tensor(check[1:])


def stabilizer_supports(generators):
    """Enumerate the phase-free group as paired X/Z masks, then take supports."""
    group = {(0, 0)}
    for word in generators:
        x = sum(1 << i for i, p in enumerate(word) if p in "XY")
        z = sum(1 << i for i, p in enumerate(word) if p in "ZY")
        group |= {(a ^ x, b ^ z) for a, b in group}
    return [x | z for x, z in group]


def cut_cost(supports, left):
    local_left = sum((s & ~left) == 0 for s in supports)
    local_right = sum((s & left) == 0 for s in supports)
    return int(log2(len(supports)) - log2(local_left) - log2(local_right))


def parity_kraus(check, split, good_pair):
    """Resolve both X readouts of an actual two-control remote-parity circuit."""
    word = check[1:]
    n = len(word)
    dim = 2**n
    eye = np.eye(dim)
    if all(p == "I" for p in word[:split]) or all(p == "I" for p in word[split:]):
        observable = signed(check)
        return [(bit, (eye + (-1)**bit * observable) / 2) for bit in range(2)]

    left = tensor(word[:split] + "I" * (n - split))
    right = tensor("I" * split + word[split:])
    if check[0] == "-":
        left = -left
    # Controls come first in order A,B. Each side acts on its own data.
    controlled = np.zeros((4 * dim, 4 * dim), dtype=complex)
    for a, b in product(range(2), repeat=2):
        block = slice((2 * a + b) * dim, (2 * a + b + 1) * dim)
        controlled[block, block] = (left if a else eye) @ (right if b else eye)
    bell = np.array([1, 0, 0, 1]) / sqrt(2)
    # Using subnormalized kets incorporates the classical mixture weights.
    resources = [bell] if good_pair else [np.eye(4)[i] / sqrt(2) for i in (0, 3)]
    x_bras = [np.array([1, (-1)**i]) / sqrt(2) for i in range(2)]
    result = []
    for resource in resources:
        prepared = controlled @ np.kron(resource[:, None], eye)
        for u, v in product(range(2), repeat=2):
            readout = np.kron(np.kron(x_bras[u], x_bras[v]), eye)
            result.append((u ^ v, readout @ prepared))
    return result


def ideal_sectors(checks):
    """Joint spectral projectors, including only consistent signed outcomes."""
    dim = len(signed(checks[0]))
    branches = {(): np.eye(dim)}
    for check in checks:
        observable = signed(check)
        next_branches = {}
        for bits, prev in branches.items():
            for bit in range(2):
                p = (prev + (-1)**bit * observable @ prev) / 2
                if np.linalg.norm(p) > TOL:
                    next_branches[bits + (bit,)] = p
        branches = next_branches
    return branches


def check_channel(name, basis, listed, split):
    n = len(basis[0]) - 1
    dim = 2**n
    supports = stabilizer_supports([s[1:] for s in basis])
    chi = cut_cost(supports, (1 << split) - 1)
    crossings = [
        i for i, s in enumerate(basis)
        if any(p != "I" for p in s[1:1 + split]) and any(p != "I" for p in s[1 + split:])
    ]
    assert len(crossings) == chi
    basis_sectors = ideal_sectors(basis)
    listed_sectors = ideal_sectors(listed)
    assert len(basis_sectors) == len(listed_sectors) == 2**len(basis)
    labels = {}
    for bits, proj in basis_sectors.items():
        (labels[bits],) = [s for s, p in listed_sectors.items() if np.allclose(p, proj)]

    for m in range(chi + 2):
        branches = [((), np.eye(dim))]
        for i, check in enumerate(basis):
            gadget = parity_kraus(check, split, i in crossings[:m])
            branches = [
                (bits + (out,), step @ prev)
                for bits, prev in branches
                for out, step in gadget
            ]
        actual = {s: np.zeros((dim**2, dim**2), complex) for s in listed_sectors}
        completeness = np.zeros((dim, dim), complex)
        for bits, op in branches:
            vector = op.reshape(-1) / sqrt(dim)
            actual[labels[bits]] += np.outer(vector, vector.conj())
            completeness += op.conj().T @ op
        np.testing.assert_allclose(completeness, np.eye(dim), atol=TOL, rtol=0)

        p = 2.0**-max(0, chi - m)
        masked = {s: np.zeros_like(block) for s, block in actual.items()}
        for true_bits, projector in basis_sectors.items():
            vector = projector.reshape(-1) / sqrt(dim)
            for flips in product((0, 1), repeat=len(crossings[m:])):
                reported = list(true_bits)
                for j, flip in zip(crossings[m:], flips):
                    reported[j] ^= flip
                masked[labels[tuple(reported)]] += p * np.outer(vector, vector.conj())
        error = 0.0
        root_fidelity = 0.0
        for s, projector in listed_sectors.items():
            np.testing.assert_allclose(actual[s], masked[s], atol=TOL, rtol=0)
            vector = projector.reshape(-1) / sqrt(dim)
            ideal = np.outer(vector, vector.conj())
            error += np.abs(np.linalg.eigvalsh(actual[s] - ideal)).sum() / 2
            root_fidelity += sqrt(max(0, np.vdot(vector, actual[s] @ vector).real))
            # Choi positivity gives E >= p*M in CP order. With trace preservation
            # this upper-bounds half diamond by 1-p; the Choi witness attains it.
            assert np.linalg.eigvalsh(actual[s] - p * ideal)[0] > -TOL
        np.testing.assert_allclose([error, root_fidelity**2], [1-p, p], atol=TOL, rtol=0)
        print(f"{name:16} chi={chi}  m={m}  half-diamond={error:.6f}  Choi-F={root_fidelity**2:.6f}")


def check_grid():
    # [[5,1,3]], standard cyclic generators; distances and k are input parameters.
    supports = stabilizer_supports(["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"])
    chi = [cut_cost(supports, mask) for mask in range(32)]
    side, n, k, distance = 3, 5, 1, 3
    sites = range(side**2)
    edges = [
        (i, j) for i in sites for j in range(i + 1, side**2)
        if abs(i // side - j // side) + abs(i % side - j % side) == 1
    ]
    widths = [sum((i < t) != (j < t) for i, j in edges) for t in range(side**2 + 1)]
    assert max(widths) <= side + 1
    chunks = ceil(n / (distance - 1))
    tested = 0
    min_peak = max(chi)
    for placement in permutations(sites, n):
        labels = sorted(range(n), key=placement.__getitem__)
        loads = []
        for length in range(distance - 1, n, distance - 1):
            final_site = placement[labels[length - 1]]
            mask = sum(1 << j for j, site in enumerate(placement) if site <= final_site)
            assert mask.bit_count() == length
            loads.append(chi[mask])
        assert len(loads) == chunks - 1
        assert max(loads) * (chunks - 1) >= k
        min_peak = min(min_peak, max(loads))
        tested += 1
    print(f"[[5,1,3]] {side}x{side} row-major sweep: {tested} labeled placements, "
          f"max boundary {max(widths)}, minimum of peak interior-prefix chi {min_peak}.")


if __name__ == "__main__":
    check_channel("local signs", ("-YI", "+IZ"), ("-YZ", "+IZ", "-YI"), 1)
    check_channel("degenerate ZZ", ("+ZZ",), ("+ZZ",), 1)
    check_channel("Bell", ("+XX", "+ZZ"), ("-YY", "+XX", "+ZZ"), 1)
    check_channel("non-CSS logical", ("+XXI", "-YZX"), ("-YZX", "-ZYX", "+XXI"), 2)
    check_grid()
