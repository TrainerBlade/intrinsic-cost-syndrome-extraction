"""Reconstruct the HGP45 layers, verify the coherent instrument, and test a bad order.

The two strings give the time labels of Sec. S4 in row order, on each support
in increasing order. The two 6-by-6 indices and the two 3-by-3 indices are
both flattened with the second index varying fastest. No search is needed.
"""
import json
from pathlib import Path

import numpy as np
import stim

X = "4165 6154 31642 2153 41625 41652 3612 4635 36254 6325 35142 56124 4362 1253 41635 3245 41652 51624"
Z = "1263 5413 5264 5123 1263 5613 53261 35261 23461 6534 5364 1623 54316 32416 35216 24361 45261 32561"
ROOT = Path(__file__).parent / "circuits/published-circuit-study/results/hgp45"


def reconstruct():
    j = (np.arange(1, 7) >> np.arange(3)[:, None]) & 1
    i, e = np.eye(6, dtype=int), np.eye(3, dtype=int)
    x = np.hstack([np.kron(j, i), np.kron(e, j.T)])
    z = np.hstack([np.kron(i, j), np.kron(j.T, e)])
    assert not np.any((x @ z.T) % 2)
    supports = [np.flatnonzero(row).tolist() for row in np.vstack([x, z])]
    masks = [sum(1 << q for q in supp) for supp in supports]
    assert json.loads((ROOT / "definition.json").read_text())["rows"] == (
        [[v, 0, 0] for v in masks[:18]] + [[0, v, 0] for v in masks[18:]])
    times = np.zeros((36, 45), dtype=int)
    layers = [[] for _ in range(8)]
    for a, (supp, word) in enumerate(zip(supports, X.split()+Z.split(), strict=True)):
        layers[0].append(["RX" if a < 18 else "R", 45+a])
        layers[7].append(["MX" if a < 18 else "M", 45+a])
        for q, t in zip(supp, map(int, word), strict=True):
            assert 1 <= t <= 6
            times[a, q] = t
            layers[t].append(["CX", 45+a, q] if a < 18 else ["CX", q, 45+a])
    for layer in layers:
        sites = [q for gate in layer for q in gate[1:]]
        assert len(sites) == len(set(sites))
    assert [len(layer) for layer in layers[1:-1]] == [28, 27, 27, 23, 27, 30]
    assert (x.sum(axis=0) + z.sum(axis=0)).max() == 6
    assert np.count_nonzero(x @ z.T) == 81
    for a, b in zip(*np.nonzero(x @ z.T)):
        shared = np.flatnonzero(x[a] & z[b])
        assert len(shared) == 2 and len(set(times[a, shared] < times[b+18, shared])) == 1

    def state(order):
        # Data 0..44, records 45..80, references 81..125. The ideal
        # dilation controls every Pauli by a |+> record, then applies H.
        sim = stim.TableauSimulator()
        for q in range(45):
            sim.h(q)
            sim.cx(q, 81+q)
        if order is None:
            for a, supp in enumerate(supports):
                sim.h(45+a)
                for q in supp:
                    (sim.cx if a < 18 else sim.cz)(45+a, q)
                sim.h(45+a)
        else:
            sim.h(*range(45, 63))
            for t in order:
                for _, c, target in layers[t]:
                    sim.cx(c, target)
            sim.h(*range(45, 63))
        return sim.canonical_stabilizers()

    target = state(None)
    assert len(target) == 126
    assert state(range(1, 7)) == target
    assert state([2, 1, 3, 4, 5, 6]) != target
    return layers


if __name__ == "__main__":
    assert reconstruct() == json.loads((ROOT / "six-layer-schedule.json").read_text())
    print("HGP45 passed: 162 incidences, 81 pairs, signed Choi state, bad order rejected.")
