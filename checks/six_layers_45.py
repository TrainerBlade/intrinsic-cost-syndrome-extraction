"""Check a circuit with six layers of CNOT gates for the [[45,9,3]] hypergraph product code on its Tanner graph.

Run: python3 six_layers_45.py
A CNOT circuit permutes basis states linearly, so two CNOT circuits with the same map over F_2 are the same unitary.
"""
l = 6
X = "4165 6154 31642 2153 41625 41652 3612 4635 36254 6325 35142 56124 4362 1253 41635 3245 41652 51624".split()
Z = "1263 5413 5264 5123 1263 5613 53261 35261 23461 6534 5364 1623 54316 32416 35216 24361 45261 32561".split()

J = [[(p + 1) >> a & 1 for p in range(l)] for a in range(3)]      # columns are 1..6 in binary, lowest digit first
n = l * l + 9
big = lambda p, q: l * p + q                                       # data qubit (p,q) of the 6 x 6 block
small = lambda a, b: l * l + 3 * a + b                             # data qubit (a,b) of the 3 x 3 block
HX = [sorted([big(p, q) for p in range(l) if J[a][p]] + [small(a, b) for b in range(3) if J[b][q]])
      for a in range(3) for q in range(l)]
HZ = [sorted([big(p, q) for q in range(l) if J[b][q]] + [small(a, b) for a in range(3) if J[a][p]])
      for p in range(l) for b in range(3)]

mask = lambda s: sum(1 << i for i in s)


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h not in basis:
                basis[h] = v
                break
            v ^= basis[h]
    return len(basis)


assert all(bin(mask(x) & mask(z)).count("1") % 2 == 0 for x in HX for z in HZ)
assert n - rank(map(mask, HX)) - rank(map(mask, HZ)) == 9
checks = [("X", s, w) for s, w in zip(HX, X)] + [("Z", s, w) for s, w in zip(HZ, Z)]
layers = {}
for c, (kind, support, word) in enumerate(checks):
    assert len(support) == len(word)                               # one gate for every edge of the Tanner graph
    for q, digit in zip(support, word):
        layers.setdefault(int(digit), []).append((n + c, q) if kind == "X" else (q, n + c))
for gates in layers.values():
    used = [x for gate in gates for x in gate]
    assert len(used) == len(set(used))                             # every layer is a matching


def linear_map(gates):
    rows = [1 << i for i in range(n + len(checks))]
    for control, target in gates:
        rows[target] ^= rows[control]
    return rows


circuit = [g for k in sorted(layers) for g in layers[k]]
ideal = [(n + c, q) for c, (t, s, _) in enumerate(checks) if t == "X" for q in s]
ideal += [(q, n + c) for c, (t, s, _) in enumerate(checks) if t == "Z" for q in s]
assert linear_map(circuit) == linear_map(ideal)                    # all X checks, then all Z checks
swapped = [g for k in (2, 1, 3, 4, 5, 6) for g in layers[k]]
assert linear_map(swapped) != linear_map(ideal)                    # control: the order of the layers matters
print("exact: six layers with", [len(layers[k]) for k in sorted(layers)], "CNOT gates, T_2 = 6 and D = 8")
