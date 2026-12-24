"""Independent exact checks of the rotated-patch schedule, cuts and last layer."""

import argparse
import json
from collections import defaultdict
from itertools import product
from pathlib import Path


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            leading_bit = row & -row
            if leading_bit not in pivots:
                pivots[leading_bit] = row
                break
            row ^= pivots[leading_bit]
    return len(pivots)


def checks_from_paths(height, width):
    """Assign every horizontal pair to one X face and every vertical pair to one Z face."""
    checks = defaultdict(list)
    for row in range(height):
        for col in range(width - 1):
            upper = row if (row + col) % 2 else row - 1
            checks[upper, col, "X"].extend([(row, col), (row, col + 1)])
    for col in range(width):
        for row in range(height - 1):
            left = col - (row + col) % 2
            checks[row, left, "Z"].extend([(row, col), (row + 1, col)])
    return checks


def compare_archive(folder, size, words):
    path = folder / f"surface{size}-native" / "definition.json"
    case = json.loads(path.read_text())
    n = size * size
    assert case["n"] == n and case["hardware"]["N"] == 2 * n - 1
    assert all(phase == 0 for _, _, phase in case["rows"])
    assert sorted(words) == sorted(x | (z << n) for x, z, _ in case["rows"])
    edges = {frozenset((ancilla, q))
             for ancilla, (x, z, _) in zip(case["ancillas"], case["rows"], strict=True)
             for q in range(n) if ((x | z) >> q) & 1}
    assert edges == set(map(frozenset, case["hardware"]["edges"]))


def check_schedule(checks, n, width):
    # Each wire carries a binary linear form in all initial data AND ancilla bits.
    layers = [[], [], [], []]
    for ancilla, ((i, j, kind), points) in enumerate(checks.items(), n):
        for row, col in points:
            time = 2 * (row - i) + col - j
            data = row * width + col
            edge = (ancilla, data) if kind == "X" else (data, ancilla)
            layers[time].append(edge)
    wires = [1 << q for q in range(2 * n - 1)]
    expected = wires.copy()
    for layer in layers:
        assert len({q for edge in layer for q in edge}) == 2 * len(layer)
        for control, target in layer:
            wires[target] ^= wires[control]
    # Independent reference order: complete every X check before any Z check.
    for kind in ("X", "Z"):
        for ancilla, ((_, _, axis), points) in enumerate(checks.items(), n):
            if axis != kind:
                continue
            for row, col in points:
                data = row * width + col
                if kind == "X":
                    expected[data] ^= expected[ancilla]
                else:
                    expected[ancilla] ^= expected[data]
    assert wires == expected


def check_patch(height, width, comb_rows, archive=None):
    n = height * width
    checks = checks_from_paths(height, width)
    words = [sum(1 << (r * width + c + (n if axis == "Z" else 0)) for r, c in points)
             for (_, _, axis), points in checks.items()]
    assert binary_rank(words) == len(words) == n - 1
    if archive is not None:
        compare_archive(archive, height, words)
    check_schedule(checks, n, width)
    count = 0
    for k in comb_rows:
        loads = defaultdict(int)
        rank_sum = 0
        for parity in (0, 1):
            mask = (1 << (k * width)) - 1
            mask |= sum(1 << (k * width + c) for c in range(parity, width, 2))
            mask |= mask << n
            for side in (mask, ~mask):
                restricted = [word & side for word in words if word & side]
                assert binary_rank(restricted) == len(restricted)
            chi = binary_rank(word & mask for word in words)
            chi += binary_rank(word & ~mask for word in words) - len(words)
            assert chi == 2 * width - 1
            rank_sum += chi
            for face, points in checks.items():
                for row, col in points:
                    data_upper = (mask >> (row * width + col)) & 1
                    loads[face, row, col] += data_upper != (face[0] < k)
            count += 1
        assert all(load == int(row == k) for (_, row, _), load in loads.items())
        assert sum(loads.values()) == rank_sum == 4 * width - 2
        assert (rank_sum + width - 1) // width == 4
    return count


def check_terminal():
    """Check all matrix elements using exact Gaussian integers and dyadic halves."""
    pauli = {"X": ((0, 1), (1, 0)), "Y": ((0, -1j), (1j, 0)), "Z": ((1, 0), (0, -1))}
    # Unnormalized eigenbras, in eigenvalue order +1, -1.
    bras = {"X": ((1, 1), (1, -1)), "Y": ((1, -1j), (1, 1j)), "Z": ((1, 0), (0, 1))}
    count = 0
    for discard, sign in product(range(2), (1, -1)):
        for gate in ("CX", "CZ"):
            basis = "X" if gate == "CX" and discard == 1 else "Z"
            bra = bras[basis][sign == -1]
            for control, target, kept in product(range(2), repeat=3):
                input_bits = (control, target)
                output = (control, target ^ control) if gate == "CX" else input_bits
                phase = (-1) ** (control * target) if gate == "CZ" else 1
                actual = phase * bra[output[discard]] * (kept == output[1 - discard])
                local = input_bits[1 - discard]
                if gate == "CX" and discard == 0:
                    factor = kept == (local ^ (sign == -1))
                else:
                    factor = (kept == local) * sign ** local
                assert actual == bra[input_bits[discard]] * factor
            count += 1
        for first, second, outcome in product(pauli, pauli, (1, -1)):
            axes = first, second
            bra = bras[axes[discard]][sign == -1]
            for x, y, kept in product(range(2), repeat=3):
                actual = 0
                for traced in range(2):
                    a, b = (traced, kept) if discard == 0 else (kept, traced)
                    coeff = pauli[first][a][x] * pauli[second][b][y]
                    actual += bra[traced] * (int((a, b) == (x, y)) + outcome * coeff) / 2
                local = (x, y)[1 - discard]
                factor = (int(kept == local) + outcome * sign * pauli[axes[1 - discard]][kept][local]) / 2
                assert actual == bra[(x, y)[discard]] * factor
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions execute.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="Also compare the two archived surface definitions in this results folder.")
    args = parser.parse_args()
    rectangle_count = sum(check_patch(h, w, range(1, h - 1), args.archive if h == w and h in (3, 5) else None)
                          for h, w in product(range(3, 15), repeat=2))
    large_count = sum(check_patch(d, d, (1, d // 2, d - 2)) for d in range(15, 42, 2))
    print(f"Rectangle cuts {rectangle_count}, larger square cuts {large_count}, terminal contractions {check_terminal()}")
    if args.archive:
        print("Archived d=3 and d=5 check sets, site counts and physical edges match.")
