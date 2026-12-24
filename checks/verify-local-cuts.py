"""Cross-check Appendix F.2 with SAT and the rank on the selected legs.

Run with CPython 3.13 and python-sat 1.9.dev27. This independent review
program reads no manuscript or archive files. For a pure stabilizer state
on the input and output copies, the entropy on terminal set T equals the
binary rank of the generators restricted to T minus |T|. The paper's
local test upper-bounds this entropy by 2|T| minus the number of legs
from the selected middle tensors and any certified idle outer positions.

A satisfying assignment is only a pattern that passes these necessary
conditions. It need not realize the instrument. In particular, the 3 by 3
case still requires the separate test in Appendix F.1.
"""

import itertools as it
from functools import cache

import pysat
from pysat.card import CardEnc, EncType, IDPool
from pysat.solvers import Solver


def test_patch(d):
    """Return feasibility of the relaxed one- and two-tensor conditions."""
    n = d * d
    grid = {(r, c): d * r + c for r in range(d) for c in range(d)}
    supports = []
    hx, hz = [], []
    for i, j in it.product(range(d + 1), repeat=2):
        x = (i + j) % 2 == 1
        if (i in (0, d) and not x) or (j in (0, d) and x):
            continue
        cells = tuple(
            q for (r, c), q in grid.items() if r in (i - 1, i) and c in (j - 1, j)
        )
        assert len(cells) in (2, 4)
        supports.append(cells)
        (hx if x else hz).append(cells)
    assert len(supports) == n - 1 and all(
        len(set(u) & set(v)) % 2 == 0 for u in hx for v in hz
    )

    # For the pure Choi stabilizer the entropy of T is rank of the
    # stabilizer restricted to T minus |T|. Generate its columns directly.
    def columns(h, logical):
        return [
            sum((q in row) << (2 * r + b) for r, row in enumerate(h))
            | ((q in logical) << (2 * len(h)))
            for b in (0, 1)
            for q in range(n)
        ]

    G = (columns(hx, range(0, n, d)), columns(hz, range(d)))

    def rank(cols):
        basis = []
        for x in cols:
            for b in basis:
                x = min(x, x ^ b)
            if x:
                basis.append(x)
        return len(basis)

    @cache
    def entropy(T):
        return sum(rank([col[j] for j in T]) for col in G) - len(T)

    allpos = frozenset(range(2 * n))
    assert entropy(allpos) == 0 and all(entropy(frozenset({j})) == 1 for j in allpos)
    # A literal denotes one check trajectory with explicit unused outer
    # positions on its middle data site, or a data site with no middle gate.
    opts = []

    def add(check, a, m, b):
        ends = [
            u
            for u in [a, m, None if b is None else n + b, None if m is None else n + m]
            if u is not None
        ]
        legset = frozenset(ends)
        taken = {
            (layer, site) for layer, site in enumerate((a, m, b)) if site is not None
        }
        if check is not None:
            taken.add((3, check))
        optional = (
            []
            if m is None
            else [(layer, m) for layer in (0, 2) if (layer, m) not in taken]
        )
        for flags in it.product((False, True), repeat=len(optional)):
            idle = {pos for pos, y in zip(optional, flags) if y}
            charge = len(ends) + len(idle)
            if entropy(legset) <= 2 * len(legset) - charge:
                opts.append((taken | idle, legset, charge))

    for m in range(n):
        add(None, None, m, None)
    for j, h in enumerate(supports):
        for args in it.product((None,) + h, repeat=3):
            add(j, *args)
    # Require one literal for each check and each data-layer position.
    pool = IDPool(start_from=len(opts) + 1)
    with Solver(name="cadical195") as solver:
        for layer in range(4):
            for q in range(n - (layer == 3)):
                xs = [
                    i
                    for i, (positions, _, _) in enumerate(opts, 1)
                    if (layer, q) in positions
                ]
                assert xs
                solver.append_formula(
                    CardEnc.equals(xs, bound=1, encoding=EncType.seqcounter, vpool=pool)
                )
        conflicts = 0
        for (i, (p, u, a)), (j, (q, v, b)) in it.combinations(enumerate(opts, 1), 2):
            # Disjoint legs satisfy the bound by subadditivity.
            if u.isdisjoint(v) or not p.isdisjoint(q):
                continue
            T = u | v
            if entropy(T) > 2 * len(T) - a - b:
                solver.add_clause([-i, -j])
                conflicts += 1
        print(
            f"Side {d}, {len(opts)} choices, {conflicts} rank conflicts, {solver.nof_vars()} variables, {solver.nof_clauses()} active clauses",
            flush=True,
        )
        success = solver.solve()
        print("SAT", success, solver.accum_stats(), flush=True)
        if success != (d == 3):
            raise RuntimeError(f"unexpected solution status at side {d}")
        assert len(opts) == {3: 641, 4: 1231, 5: 2001}[d]
        return success


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    print(f"PySAT {pysat.__version__} using CaDiCaL 1.9.5")
    for size in (3, 4, 5):
        test_patch(size)
