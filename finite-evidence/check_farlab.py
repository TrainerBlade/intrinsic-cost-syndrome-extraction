"""Optional cross-check of a pre-existing six-layer schedule.

Use Python with Stim 1.16.0. Supply a directory containing memory_x.stim,
memory_z.stim and 45-9-3.json from Unitary Foundation's qldpc-challenge
commit 4ec668612e74649dfe023d452e537764ba2b389f (FarLab, 2026-11-23).
The files are read as data and are not distributed in this archive.
See README.md for paths. This tests ideal rounds, not circuit distance.
"""

import hashlib
import json
import sys
from pathlib import Path

import stim

HASHES = {
    "45-9-3.json": "619b015428a815a307eb9f86a170f470c89eacb8c81078bee6fd53b59b2c5546",
    "memory_x.stim": "340eccddf1a4fbf250d8b579847e7f56212c77fc024fd635cb9321f59925f423",
    "memory_z.stim": "464d90c228c6b3d7683af8451c5a0e92051f96f3b5285440066c3d0084bb1af1",
}
P = (0, 2, 5, 3, 4, 1)


def relabel(q):
    # Replace every index of size six by P(index). Leave size-three indices alone.
    if q < 36:
        return 6 * P[q // 6] + P[q % 6]
    if q < 45:
        return q
    if q < 63:
        return 45 + 6 * ((q - 45) // 6) + P[(q - 45) % 6]
    return 63 + 3 * P[(q - 63) // 3] + (q - 63) % 3


def choi(rows, layers=None):
    s = stim.TableauSimulator()
    for q in range(45):
        s.h(q)
        s.cx(q, 81 + q)
    if layers is None:
        for a in range(45, 81):
            s.h(a)
            for q in sorted(rows[a]):
                (s.cx if a < 63 else s.cz)(a, q)
            s.h(a)
    else:
        s.h(*range(45, 63))
        for gates in layers:
            for c, t in gates:
                s.cx(c, t)
        s.h(*range(45, 63))
    return s.canonical_stabilizers()


def verify(folder):
    for name, digest in HASHES.items():
        assert hashlib.sha256((folder / name).read_bytes()).hexdigest() == digest
    assert sorted(map(relabel, range(81))) == list(range(81))
    checks = json.loads((folder / "45-9-3.json").read_text())["checks"]
    rows = {
        relabel(i): set(map(relabel, row))
        for i, row in enumerate(checks["X"] + checks["Z"], 45)
    }
    base = Path(__file__).parent / "circuits/published-circuit-study/results/hgp45"
    masks = json.loads((base / "definition.json").read_text())["rows"]
    assert masks == [
        [sum(1 << q for q in rows[a]) if (a < 63) == (i == 0) else 0 for i in range(2)]
        + [0]
        for a in range(45, 81)
    ]
    expected = {(a, q) if a < 63 else (q, a) for a, row in rows.items() for q in row}
    target = choi(rows)
    assert len(expected) == 162 and len(target) == 126
    sizes = []
    for basis in ("x", "z"):
        whole = stim.Circuit.from_file(folder / f"memory_{basis}.stim").without_noise()
        ticks = [[]]
        for op in whole.flattened():
            if op.name == "TICK":
                ticks.append([])
            elif op.name not in ("DETECTOR", "OBSERVABLE_INCLUDE", "QUBIT_COORDS"):
                ticks[-1].append((op.name, [v.value for v in op.targets_copy()]))
        assert len(ticks) == 26
        for j in (1, 9, 17):
            assert ticks[j] == [("RX", list(range(45, 63))), ("R", list(range(63, 81)))]
            assert ticks[j + 7] == [
                ("MX", list(range(45, 63))),
                ("M", list(range(63, 81))),
            ]
            layers = []
            for tick in ticks[j + 1 : j + 7]:
                ((name, flat),) = tick
                assert (
                    name == "CX" and len(flat) == len(set(flat)) and len(flat) % 2 == 0
                )
                labs = list(map(relabel, flat))
                layers.append(list(zip(labs[::2], labs[1::2])))
            assert sum(map(len, layers)) == 162 and set().union(*layers) == expected
            assert choi(rows, layers) == target
            sizes.append(list(map(len, layers)))
    assert all(s == sizes[0] for s in sizes)
    assert sorted(sizes[0]) != sorted([28, 27, 27, 23, 27, 30])
    print("FarLab: 36 supports, 162 directed edges and 126 signed stabilizers agree.")
    print("Both bases, all three rounds, layer sizes", sizes[0])


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
