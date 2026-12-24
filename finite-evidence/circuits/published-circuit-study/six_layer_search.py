"""Search for a six-layer interleaved CNOT schedule in the scheduling model of Zhang et al.

Usage: python -I six_layer_search.py results/CASE/definition.json OUT_SCHEDULE.json SEED [MAX_ITERATIONS]

The archived schedules come from seed 1 (color19) and seed 13 (color37) with the default limit
for color19 and MAX_ITERATIONS=40000000 for color37, run on CPython 3.14.

Model (Zhang et al., arXiv:2603.21499v1, Sec. IV; constraints as in their smt.py):
one ancilla per given check, one CNOT per edge of the Tanner graph, times 0..T-1,
distinct times at every data qubit and at every ancilla, and for every X check and
Z check with overlapping supports an even number of shared data qubits on which the
X gate precedes the Z gate.  The search is our own simulated annealing; it uses no
code of Zhang et al.  The output uses the schedule format of the archive:
layer 0 prepares the ancillas, layers 1..T hold the CNOT gates, layer T+1 measures.
"""
import json, math, random, sys

def bits(m):
    out, i = [], 0
    while m:
        if m & 1:
            out.append(i)
        m >>= 1; i += 1
    return out

def main():
    d = json.load(open(sys.argv[1])); out = sys.argv[2]; seed = int(sys.argv[3])
    T = 6
    rng = random.Random(seed)
    checks = []  # (type, support, ancilla)
    for row, anc in zip(d['rows'], d['ancillas']):
        x, z = row[0], row[1]
        assert (x == 0) != (z == 0), 'CSS rows expected'
        checks.append(('X' if x else 'Z', bits(x or z), anc))
    # time assignment: t[c][q]
    t = []
    for typ, supp, anc in checks:
        times = rng.sample(range(T), len(supp))
        t.append(dict(zip(supp, times)))
    xs = [i for i, c in enumerate(checks) if c[0] == 'X']
    zs = [i for i, c in enumerate(checks) if c[0] == 'Z']
    pairs = []
    for a in xs:
        for b in zs:
            ov = sorted(set(checks[a][1]) & set(checks[b][1]))
            if ov:
                pairs.append((a, b, ov))
    pairs_of = {i: [] for i in range(len(checks))}
    for p, (a, b, ov) in enumerate(pairs):
        pairs_of[a].append(p); pairs_of[b].append(p)
    on_qubit = {}
    for i, (typ, supp, anc) in enumerate(checks):
        for q in supp:
            on_qubit.setdefault(q, []).append(i)

    def qcost(q):
        seen = {}
        c = 0
        for i in on_qubit[q]:
            s = t[i][q]
            c += seen.get(s, 0)
            seen[s] = seen.get(s, 0) + 1
        return c

    def pcost(p):
        a, b, ov = pairs[p]
        return sum(1 for q in ov if t[a][q] < t[b][q]) % 2

    def total():
        return sum(qcost(q) for q in on_qubit) + sum(pcost(p) for p in range(len(pairs)))

    cost = total()
    temp = 2.0
    it = 0
    maxit = int(sys.argv[4]) if len(sys.argv) > 4 else 4_000_000
    while cost > 0 and it < maxit:
        it += 1
        i = rng.randrange(len(checks))
        supp = checks[i][1]
        q1 = rng.choice(supp)
        used = set(t[i].values())
        free = [s for s in range(T) if s not in used]
        if free and rng.random() < 0.3:
            move = ('set', q1, rng.choice(free))
            touched_q = [q1]
        else:
            q2 = rng.choice(supp)
            if q2 == q1:
                continue
            move = ('swap', q1, q2)
            touched_q = [q1, q2]
        before = sum(qcost(q) for q in touched_q) + sum(pcost(p) for p in pairs_of[i])
        old = dict(t[i])
        if move[0] == 'set':
            t[i][q1] = move[2]
        else:
            t[i][q1], t[i][move[2]] = t[i][move[2]], t[i][q1]
        after = sum(qcost(q) for q in touched_q) + sum(pcost(p) for p in pairs_of[i])
        delta = after - before
        if delta <= 0 or rng.random() < math.exp(-delta / temp):
            cost += delta
        else:
            t[i] = old
        if it % 20000 == 0:
            temp = max(0.05, temp * 0.97)
        if it % 3_000_000 == 0:
            temp = 1.0
    assert cost == total()
    if cost:
        print(json.dumps(dict(status='fail', cost=cost, iterations=it)))
        sys.exit(1)
    # independent re-check of the model constraints
    for q, lst in on_qubit.items():
        assert len({t[i][q] for i in lst}) == len(lst)
    for i in range(len(checks)):
        assert len(set(t[i].values())) == len(t[i])
    for a, b, ov in pairs:
        assert sum(1 for q in ov if t[a][q] < t[b][q]) % 2 == 0
    steps = [[['RX' if c[0] == 'X' else 'R', c[2]] for c in checks]]
    for s in range(T):
        layer = []
        for i, (typ, supp, anc) in enumerate(checks):
            for q in supp:
                if t[i][q] == s:
                    layer.append(['CX', anc, q] if typ == 'X' else ['CX', q, anc])
        steps.append(layer)
    steps.append([['MX' if c[0] == 'X' else 'M', c[2]] for c in checks])
    json.dump(steps, open(out, 'w'))
    print(json.dumps(dict(status='found', seed=seed, iterations=it, layers=T,
                          cnots=sum(len(l) for l in steps[1:-1]))))

if __name__ == '__main__':
    main()
