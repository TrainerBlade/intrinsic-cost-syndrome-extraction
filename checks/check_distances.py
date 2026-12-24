"""Recheck specified CSS code distances against the archived binary matrices.

Usage: python3 check_distances.py /path/to/finite-evidence.zip
Requires NumPy and a C++17 compiler. No executable from the ZIP is used.
"""

import argparse
import io
import json
import subprocess
import tempfile
from pathlib import Path
from zipfile import ZipFile

import numpy as np


def cases(archive):
    prefix = "finite-evidence/"
    for n, width, distance in [(72, 6, 6), (108, 9, 10), (144, 6, 12), (288, 12, 18)]:
        if n <= 108:
            src = prefix + f"circuits/published-circuit-study/results/bb{n}/definition.json"
            definition = json.loads(archive.read(src))
            rows = definition["rows"]
            if definition["n"] != n or len(rows) != n:
                raise ValueError(f"bb{n}: unexpected code size or check count")
            for u, v, _ in rows:
                if any(type(mask) is not int or mask < 0 or mask.bit_length() > n for mask in (u, v)):
                    raise ValueError(f"bb{n}: check mask outside the data qubits")
                if bool(u) == bool(v):
                    raise ValueError(f"bb{n}: expected one nonzero X or Z mask per check")
            x, z = [
                np.array([[(r[a] >> j) & 1 for j in range(n)] for r in rows if r[a]])
                for a in (0, 1)
            ]
        else:
            label = "gross" if n == 144 else "two-gross"
            x, z = [read_matrix(archive, prefix + f"numerics/data/{label}-H{s}.npy") for s in "xz"]
        if x.shape != (n // 2, n) or z.shape != x.shape:
            raise ValueError(f"bb{n}: unexpected check matrix dimensions")
        # The four stored matrices use two different orders of the torus coordinates.
        cells = n // 2
        height = cells // width
        block, pos = divmod(np.arange(n), cells)
        row, col = divmod(pos, width)
        shifts = [
            block * cells + ((row + i) % height) * width + (col + j) % width
            for i, j in [(1, 0), (0, 1)]
        ]
        yield f"bb{n}", x, z, distance, shifts

    for n, d in [(150, 10), (200, 12), (300, 14)]:
        folder = prefix + f"mitten/processor_codes/mitten/[[{n},{n // 5},{d}]]/"
        x, z = [read_matrix(archive, folder + f"H{s}.npy") for s in "xz"]
        if x.shape != (2 * (n // 5), n) or z.shape != x.shape:
            raise ValueError(f"mitten{n}: unexpected check matrix dimensions")
        block, j = divmod(np.arange(n), n // 5)
        shifts = [60 * block + (j + 6) % 60] if n == 300 else []
        yield f"mitten{n}", x, z, d, shifts


def read_matrix(archive, name):
    return np.load(io.BytesIO(archive.read(name)), allow_pickle=False)


def representatives(x, z, shifts):
    """Take one starting qubit per orbit only after proving each symmetry."""
    n = x.shape[1]
    seen, reps = set(), []
    for p in shifts:
        if sorted(p) != list(range(n)):
            raise ValueError("Invalid permutation")
        for h in [x, z]:
            if sorted(map(tuple, h)) != sorted(map(tuple, h[:, p])):
                raise ValueError("Shift does not preserve check rows")
    for q in range(n):
        if q not in seen:
            reps.append(q)
            todo = [q]
            while todo:
                j = todo.pop()
                if j not in seen:
                    seen.add(j)
                    todo.extend(p[j] for p in shifts)
    return reps


def rank(a):
    """Independent check of each returned witness by binary row reduction."""
    b = a.copy()
    r = 0
    for column in b.T:
        candidates = np.flatnonzero(column[r:])
        if len(candidates):
            pivot = r + candidates[0]
            b[[r, pivot]] = b[[pivot, r]]
            b[r + 1 :] ^= column[r + 1 :, None] * b[r]
            r += 1
    return r


def check(program, name, h, s, distance, reps):
    n = h.shape[1]
    # Pad only to separate the two row blocks for the pruning bound.
    if name.startswith("mitten"):
        g = n // 5
        if n % 5 or g > 64 or h.shape[0] != 2 * g:
            raise ValueError(f"{name}: expected two row blocks of at most 64 checks each")
        h = np.vstack([h[:g], np.zeros((64 - g, n), dtype=int), h[g:]])
    matrix = np.vstack([h, s])
    binary = ["".join(map(str, row)) for row in matrix]
    header = f"{name} {n} {len(h)} {len(s)} {len(reps)} {distance}"
    data = "\n".join([header, " ".join(map(str, reps)), *binary]) + "\n"
    result = subprocess.run([program], input=data, text=True, stdout=subprocess.PIPE, check=True)
    positions = list(map(int, result.stdout.split(" support ")[1].split()))
    if len(set(positions)) != distance or min(positions) < 0 or max(positions) >= n:
        raise ValueError(name)
    word = np.zeros(n, dtype=int)
    word[positions] = 1
    if (h @ word % 2).any() or rank(np.vstack([s, word])) != rank(s) + 1:
        raise ValueError("Invalid logical support")
    print(result.stdout.strip(), flush=True)


def main(path):
    with ZipFile(path) as archive, tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp) / "test"
        source = Path(__file__).with_name("table_distances.cpp")
        subprocess.run(["c++", "-O3", "-std=c++17", source, "-o", program], check=True)
        for name, x, z, distance, shifts in cases(archive):
            if not all(np.isin(a, (0, 1)).all() for a in (x, z)):
                raise ValueError(f"{name}: expected binary matrices")
            x, z = x.astype(int), z.astype(int)
            if (x @ z.T % 2).any():
                raise ValueError(f"{name}: anticommuting checks")
            reps = representatives(x, z, shifts)
            check(program, name + "X", z, x, distance, reps)
            check(program, name + "Z", x, z, distance, reps)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    main(parser.parse_args().archive)
