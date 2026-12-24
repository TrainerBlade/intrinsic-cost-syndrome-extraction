"""Small exact tests for the no-feedforward argument, without a simulator."""

from itertools import product
from collections import Counter

counts = Counter()


def span(S, v):
    return S | frozenset(x ^ v for x in S)


def test(n):
    full = (1 << n) - 1
    universe = range(1 << (n + n))

    # All isotropic subspaces for k>=1. Coordinates are (X,Z).
    def bracket(u, v):
        return (((u >> n) & v) ^ ((v >> n) & u)).bit_count() % 2

    comm = {u: frozenset(v for v in universe if not bracket(u, v)) for u in universe}
    region = [a | (a << n) for a in range(full + 1)]
    groups = {frozenset([0])}
    for dim in range(n):
        nxt = set()
        for S in groups:
            D = frozenset.intersection(*(comm[u] for u in S))
            if dim < n - 1:
                nxt.update(span(S, v) for v in D - S)
            counts["codes"] += 1

            def terms(H):
                return [{x for x in H if not x & ~m} for m in region]

            D0 = terms(D)
            S0 = terms(S)
            ok = [a == b for a, b in zip(D0, S0)]
            restrict = [{x & m for x in S} for m in region]
            for u, v in product(range(full + 1), repeat=2):
                if not u or not v or u & v:
                    continue
                w = full ^ u ^ v
                split = all((x & region[u]) in D for x in D0[u | v])
                assert split == (
                    len(restrict[u | v]) == len(restrict[u]) * len(restrict[v])
                )
                if not split:
                    counts["fail_factorization"] += 1
                    if ok[u] and ok[v] and not ok[u | v]:
                        counts["fail_union_without_split"] += 1
                    if w and ok[u] and ok[w] and not ok[u | w]:
                        counts["fail_expansion_without_split"] += 1
                    continue
                if ok[u] and ok[v]:
                    assert ok[u | v]
                    counts["union"] += 1
                if ok[u] and ok[w] and w:
                    assert ok[u | w]
                    assert all(
                        any((x & region[u]) == (g & region[u]) for g in S0[u | w])
                        for x in D0[u | w]
                    )
                    counts["expand"] += 1
        groups = nxt


for n in (2, 3, 4):
    test(n)
for t in range(1, 12):
    for L in range(6 * t, 12 * t + 3):
        # Test the discrete partition on a torus of cells. Tag the component.
        def cell(x, y):
            X, Y = x // L, y // L
            a, b = (x + 3 * t) // L, (y + 3 * t) // L
            i, j = abs(2 * (x - a * L) + 1), abs(2 * (y - b * L) + 1)
            if max(i, j) < 6 * t:
                return "C", a, b
            if i < 2 * t:
                return "V", a, Y
            if j < 2 * t:
                return "H", X, b
            return "A", X, Y

        pop = Counter(cell(x, y)[0] for x in range(L) for y in range(L))
        assert pop["C"] == 36 * t * t and pop["H"] == pop["V"] == 2 * t * (L - 6 * t)
        # Closest sites of closed boxes in every relative direction
        boxes = [
            ("A", t, L - 1 - t, t, L - 1 - t),
            ("V", -t, t - 1, 3 * t, L - 1 - 3 * t),
            ("H", 3 * t, L - 1 - 3 * t, -t, t - 1),
        ]
        for a, x, y, u, v in boxes:
            for b, p, q, r, s in boxes:
                if (a == "A") != (b == "A") or p > q or r > s or x > y or u > v:
                    continue
                for i, j in product((-L, 0, L), repeat=2):
                    if a == b and i == j == 0:
                        continue
                    assert (
                        max(0, p + i - y, x - q - i) + max(0, r + j - v, u - s - j)
                        > 2 * t
                    )
        counts["tilings"] += 1
for d in range(2, 10001):
    for t in range(1, 101):
        L = (d - 1) // (8 * t)
        if L < 6 * t:
            assert d <= 48 * t * t
        else:
            assert (
                8 * t * L < d <= 16 * t * L
                and 36 * t * t + 4 * t * (L - 6 * t) <= 6 * t * L
            )
        counts["constants"] += 1
print(counts)

assert counts == Counter(
    codes=17481,
    union=11502,
    expand=10530,
    tilings=429,
    constants=999900,
    fail_factorization=700884,
    fail_union_without_split=78084,
    fail_expansion_without_split=78084,
)
