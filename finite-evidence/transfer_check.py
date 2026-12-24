"""Exclude three interaction layers on the 31- and 49-site rotated patches.

Run python3 -I -S -B transfer_check.py. Only the standard library is used.
The relaxed one- and two-vertex tests also admit patterns at distance three.
The full 17-site test is a separate program, verify_three.cpp.
"""

from functools import lru_cache
from itertools import product


def bits(mask):
    """Yield the indices of the one bits, from low to high."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def bit(q):
    return 0 if q < 0 else 1 << q


def geometry(d):
    """Z then X check masks, full incidence supports, and Choi generators."""
    n = d * d
    faces = [[], []]
    for r, c in product(range(-1, d), repeat=2):
        color = (r + c) % 2
        if (r == -1 or r == d - 1) and color != 1:
            continue
        if (c == -1 or c == d - 1) and color != 0:
            continue
        cells = [i*d+j for i in (r, r+1) for j in (c, c+1)
                 if 0 <= i < d and 0 <= j < d]
        if len(cells) >= 2:
            faces[color].append(cells)
    masks = [[sum(bit(i) for i in a) for a in part] for part in faces]
    logical = [(1 << d) - 1, sum(bit(i*d) for i in range(d))]
    gens = [m + [x << n for x in m] + [p | (p << n)]
            for m, p in zip(masks, logical)]
    anc = faces[0] + faces[1]
    if len(anc) != n-1 or any((x & z).bit_count() % 2
                              for x in gens[1] for z in gens[0]):
        raise ValueError("bad Choi geometry")
    return anc, gens


def test(d):
    n = d*d
    anc, gens = geometry(d)

    @lru_cache(None)
    def supported(terminals):
        """Dimension of supported Choi stabilizers by nullity on complement."""
        nullity = 0
        for sector in gens:
            pivots = {}
            for z in sector:
                x = z & ~terminals
                while x and x.bit_length() in pivots:
                    x ^= pivots[x.bit_length()]
                if x:
                    pivots[x.bit_length()] = x
                else:
                    nullity += 1
        return nullity

    if supported(0) != 0 or supported((1 << (2*n)) - 1) != 2*n:
        raise ValueError("Choi generators fail independence")

    # A choice occupies an ancilla plus its (time,data) contacts. Idle middle
    # data get a separate choice with just their mandatory terminal wires.
    # A flag dx or dy denotes no outer interaction at that data site, so the
    # corresponding terminal has degree one. In this case the choice also
    # covers the unused (time,data) slot. All slots must be covered once.
    # The vertex weight is its wire count plus its degree-one flags.
    choices = []
    for a, neighbors in enumerate(anc + [[q] for q in range(n)]):
        if a < n-1:
            triples = product(neighbors + [-1], repeat=3)
        else:
            triples = [(-1, a - (n-1), -1)]
        for x, i, y in triples:
            for dx, dy in product(range(1 + (i != -1 and x != i)),
                                  range(1 + (i != -1 and y != i))):
                terminals = (bit(x) | bit(i)) | ((bit(y) | bit(i)) << n)
                weight = (x != -1) + 2*(i != -1) + (y != -1) + dx + dy
                if weight > terminals.bit_count() + supported(terminals):
                    continue
                slots = ((bit(x) | (bit(i)*dx)) | (bit(i) << n)
                         | ((bit(y) | (bit(i)*dy)) << (2*n))
                         | ((bit(a) if a < n-1 else 0) << (3*n)))
                choices.append((terminals, weight, slots))

    # Slot groups and incident-terminal lists are bitsets of choices.
    count = len(choices)
    slots_total = 4*n - 1
    groups = [0]*slots_total
    touches = [0]*(2*n)
    for k, (t, _, slots) in enumerate(choices):
        for z in bits(slots):
            groups[z] |= bit(k)
        for z in bits(t):
            touches[z] |= bit(k)

    # A pair sharing a slot cannot be selected. For two adjacent vertices,
    # also test the entire union against its available boundary wires.
    # Nonadjacent vertices need no test since their supported dimensions
    # add as a lower bound when terminal sets are disjoint.
    bad = [0]*count
    for k, (t, w, slots) in enumerate(choices):
        conflict = 0
        for z in bits(slots):
            conflict |= groups[z]
        nearby = 0
        for z in bits(t):
            nearby |= touches[z]
        for j in bits(nearby & ~conflict & (bit(k) - 1)):
            t2, w2, _ = choices[j]
            union = t | t2
            if w + w2 > union.bit_count() + supported(union):
                conflict |= bit(j)
                bad[j] |= bit(k)
        bad[k] |= conflict

    def propagate(available, required):
        """Reject a choice incompatible with every way to cover a slot."""
        while True:
            before = available
            for z in bits(required):
                options = groups[z] & available
                if not options:
                    return 0
                incompatible = available
                for j in bits(options):
                    incompatible &= bad[j]
                    if not incompatible:
                        break
                # A covering choice supplies this slot itself. Retain it.
                available &= ~incompatible | options
            if available == before:
                return available

    calls = 0

    def feasible(available, required):
        nonlocal calls
        calls += 1
        if not required:
            return True
        available = propagate(available, required)
        if not available:
            return False
        z = min(bits(required), key=lambda i: (available & groups[i]).bit_count())
        for k in bits(available & groups[z]):
            if feasible(available & ~bad[k], required & ~choices[k][2]):
                return True
        return False

    result = feasible(bit(count)-1, bit(slots_total)-1)
    print(f"d={d}: {count} choices, {calls} calls, local tests feasible={result}")
    return count, calls, result


if __name__ == "__main__":
    if test(3) != (641, 316, True):
        raise SystemExit("distance-three control changed")
    if test(4) != (1231, 3933, False):
        raise SystemExit("distance-four certificate changed")
    if test(5) != (2001, 9, False):
        raise SystemExit("distance-five certificate changed")
