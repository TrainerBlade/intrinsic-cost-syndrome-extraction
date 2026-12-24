#!/usr/bin/env python3
"""Check nine finite instances of the annular surface code construction.

The script checks distances, expansion, syndrome recovery and parallel gates.
The general existence argument is in the paper. Each finite instance uses
an explicit witness and need not use the first admissible expander.
"""
from collections import deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import hashlib
import json
import math
import random

OUT = Path(__file__).resolve().parent


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length() - 1
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def transpose_rank(rows, ncols):
    cols = [sum(((x >> j) & 1) << i for i, x in enumerate(rows))
            for j in range(ncols)]
    return rank(cols)


def annulus(L):
    faces = [(x, y) for x in range(3*L) for y in range(3*L)
             if not (L <= x < 2*L and L <= y < 2*L)]
    boundary = {}
    for x, y in faces:
        v = [(x, y), (x+1, y), (x+1, y+1), (x, y+1)]
        boundary[x, y] = [tuple(sorted((v[i], v[(i+1) % 4]))) for i in range(4)]
    edges = sorted({e for bf in boundary.values() for e in bf})
    vertices = sorted({v for e in edges for v in e})
    edge_index = {e: i for i, e in enumerate(edges)}
    stars = {v: sum(1 << i for i, e in enumerate(edges) if v in e) for v in vertices}
    zs = [sum(1 << edge_index[e] for e in boundary[f]) for f in faces]
    black = [v for v in vertices if sum(v) % 2 == 0]
    white = [v for v in vertices if sum(v) % 2 and v != (1, 0)]
    xs = [stars[v] for v in black + white]
    n = len(edges)
    assert (len(vertices), n, len(faces), len(black)) == (
        8*L*L+8*L, 16*L*L+8*L, 8*L*L, 4*L*(L+1))
    assert rank(xs) == transpose_rank(xs, n) == len(vertices)-1
    assert rank(zs) == transpose_rank(zs, n) == len(faces)
    assert all((x & z).bit_count() % 2 == 0 for x in xs for z in zs)

    # X radial logical: transverse edges at levels y=0,...,L.
    radial = {edge_index[tuple(sorted(((L, y), (L+1, y))))] for y in range(L+1)}
    xr = sum(1 << j for j in radial)
    assert all((xr & z).bit_count() % 2 == 0 for z in zs)
    assert rank(xs + [xr]) == rank(xs) + 1

    # Shortest primal closed walk having odd intersection with the radial X.
    # The parity double cover detects the nontrivial homology class exactly.
    adj = {v: [] for v in vertices}
    for j, (v, w) in enumerate(edges):
        adj[v].append((w, int(j in radial)))
        adj[w].append((v, int(j in radial)))
    dz = n+1
    for v in vertices:
        dist = {(v, 0): 0}
        todo = deque([(v, 0)])
        while todo:
            w, p = todo.popleft()
            if (w, p) == (v, 1):
                dz = min(dz, dist[w, p])
                break
            for u, sign in adj[w]:
                key = (u, p ^ sign)
                if key not in dist:
                    dist[key] = dist[w, p]+1
                    todo.append(key)
    assert dz == 4*L

    # Dual shortest path from the hole to the exterior.
    adjacent_faces = {e: [] for e in edges}
    for f in faces:
        for e in boundary[f]:
            adjacent_faces[e].append(f)
    dual = {f: [] for f in faces}
    dual.update(inner=[], outer=[])
    for e, fs in adjacent_faces.items():
        if len(fs) == 1:
            is_inner = all(L <= x <= 2*L and L <= y <= 2*L for x, y in e)
            fs = fs + ['inner' if is_inner else 'outer']
        a, b = fs
        dual[a].append(b)
        dual[b].append(a)
    dist = {'inner': 0}
    todo = deque(['inner'])
    while todo:
        a = todo.popleft()
        for b in dual[a]:
            if b not in dist:
                dist[b] = dist[a]+1
                todo.append(b)
    assert dist['outer'] == L+1
    return dict(L=L, n=n, edges=edges, stars=stars, black=black, white=white,
                faces=faces, xs=xs, zs=zs, dz=dz, dx=dist['outer'])


def positive_leading_minors(matrix):
    """Fraction-free Bareiss elimination gives exact Sylvester certificate."""
    a = [r[:] for r in matrix]
    previous = 1
    minors = []
    for k in range(len(a)):
        pivot = a[k][k]
        assert pivot > 0, (k, pivot)
        minors.append(str(pivot))
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                numerator = pivot*a[i][j]-a[i][k]*a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
        for i in range(k+1, len(a)):
            a[i][k] = 0
        previous = pivot
    return minors


def expander(B):
    rng = random.Random(20260929+B)
    permutations = []
    for _ in range(16):
        p = list(range(B))
        rng.shuffle(p)
        permutations.append(p)
    es = sorted({tuple(sorted((i, p[i]))) for p in permutations
                 for i in range(B) if i != p[i]})
    adj = [set() for _ in range(B)]
    for i, j in es:
        adj[i].add(j)
        adj[j].add(i)
    Delta = max(map(len, adj))
    assert Delta <= 32
    # Q = 2 B Laplacian - B Delta I + Delta J.
    # Positive grounded Q certifies lambda_2 > Delta/2; hence
    # |boundary S| > Delta |S|/4, and |N_ext(S)| >= |boundary S|/Delta > |S|/4.
    # This certifies the *neighbor* condition, not only its weaker edge version.
    Q = [[(2*B*len(adj[i])-B*Delta+Delta if i == j
           else Delta-2*B*int(j in adj[i])) for j in range(B)] for i in range(B)]
    assert all(sum(row) == 0 for row in Q)
    minors = positive_leading_minors([r[:-1] for r in Q[:-1]])
    return es, dict(B=B, seed=20260929+B, permutations=permutations, edges=es,
                    max_degree=Delta, spectral_certificate_matrix='2 B Laplacian - B Delta I + Delta J',
                    grounded_leading_minors=minors,
                    lambda2_strict_lower_bound=str(Fraction(Delta, 2)),
                    external_neighbor_lower_bound='|S|/4 for 0<|S|<=B/2',
                    edge_expansion_lower_bound='1/4')


def gadget_checks():
    checked_entries = 0
    for w in (2, 3, 4):
        dim = 1 << w
        for t in (0, 1):
            for source in range(dim):
                for target in range(dim):
                    # X ancilla |+>, ancilla-controlled X on each data,
                    # X-basis outcome t. Compare numerators after multiplying by 2.
                    actual_x = sum((-1)**(t*a) for a in (0, 1)
                                   if target == (source ^ ((dim-1) if a else 0)))
                    ideal_x = int(target == source) + (-1)**t*int(target == (source ^ (dim-1)))
                    assert actual_x == ideal_x
                    # Z ancilla |0>, data-controlled CNOTs, Z-basis measurement.
                    actual_z = int(target == source and source.bit_count() % 2 == t)
                    ideal_z_numerator = int(target == source)*(1+(-1)**(t+source.bit_count()))
                    assert 2*actual_z == ideal_z_numerator
                    checked_entries += 2
    return dict(weights=[2, 3, 4], exact_Kraus_entries_checked=checked_entries,
                X_gadget='K_t=(I+(-1)^t X_support)/2',
                Z_gadget='K_t=(I+(-1)^t Z_support)/2',
                ancilla_finalization='Z^t|+_t>=|+>; X^t|t>=|0>')


def packed_case(m, L):
    base = annulus(L)
    n0 = base['n']
    n = m*n0
    a = 6*L+1
    q = math.isqrt(m)
    q += q*q < m
    side = a*q
    N = side**2
    assert n <= N <= Fraction(9, 2)*n
    offsets = [(a*(j % q), a*(j // q)) for j in range(m)]
    data, centers_x, centers_z = [], [], []
    black_rows, white_rows, zs = [], [], []
    for j, (ox, oy) in enumerate(offsets):
        data.extend((ox+u[0]+v[0], oy+u[1]+v[1]) for u, v in base['edges'])
        for color, dest in [('black', black_rows), ('white', white_rows)]:
            for v in base[color]:
                dest.append(base['stars'][v] << (j*n0))
        centers_x.extend((ox+2*v[0], oy+2*v[1]) for v in base['black'])
        centers_z.extend((ox+2*x+1, oy+2*y+1) for x, y in base['faces'])
        zs.extend(z << (j*n0) for z in base['zs'])
    # Global black-first ordering of X rows and ancillas.
    centers_x.extend((ox+2*v[0], oy+2*v[1]) for ox, oy in offsets for v in base['white'])
    xs = black_rows + white_rows
    used_sites = data + centers_x + centers_z
    assert len(used_sites) == len(set(used_sites)) == 2*n-m
    assert all(0 <= x < side and 0 <= y < side for x, y in used_sites)
    assert rank(xs) == transpose_rank(xs, n) == m*(8*L*L+8*L-1)
    assert rank(zs) == transpose_rank(zs, n) == m*8*L*L
    assert n-rank(xs)-rank(zs) == m
    assert all((x & z).bit_count() % 2 == 0 for x in xs for z in zs)
    B = len(black_rows)
    assert B == 4*m*L*(L+1) and B % 8 == 0
    assert sum(row.bit_count() for row in black_rows) == n
    assert all((r & s) == 0 for r, s in combinations(black_rows, 2))
    es, cert = expander(B)
    trows, transformed = [], []
    for j in range(B):
        indices = [j] + [i for i in range(j) if (i, j) in es]
        t = sum(1 << i for i in indices)
        row = 0
        for i in indices:
            row ^= black_rows[i]
        assert row.bit_count() == sum(black_rows[i].bit_count() for i in indices)
        trows.append(t)
        transformed.append(row)
    assert rank(trows) == transpose_rank(trows, B) == B
    new_xs = transformed + white_rows
    assert rank(new_xs) == rank(xs) == rank(xs+new_xs)
    assert all((x & z).bit_count() % 2 == 0 for x in new_xs for z in zs)
    listed = new_xs + zs
    weight = max(row.bit_count() for row in listed)
    incidence = max(sum((row >> j) & 1 for row in listed) for j in range(n))
    assert weight <= 132 and incidence <= 36
    # Actual supports contain the complete block blow-up of every expander edge.
    actual_pairs = set()
    for row in transformed:
        actual_pairs.update(combinations(bits(row), 2))
    for row in black_rows:
        assert all(pair in actual_pairs for pair in combinations(bits(row), 2))
    for i, j in es:
        assert all(tuple(sorted((u, v))) in actual_pairs
                   for u in bits(black_rows[i]) for v in bits(black_rows[j]))

    def syndrome(t):
        return sum(((row & t).bit_count() % 2) << j for j, row in enumerate(trows))

    def inverse(s):
        t = 0
        for j, row in enumerate(trows):
            bit = ((s >> j) & 1) ^ ((row & t).bit_count() % 2)
            t |= bit << j
        return t

    test_vectors = list(range(1 << B)) if B <= 8 else [0, (1 << B)-1] + [1 << j for j in range(B)]
    assert all(inverse(syndrome(t)) == t for t in test_vectors)
    if B <= 8:
        # Character identity for every black-generator group element and syndrome.
        for u in range(1 << B):
            old_coeff = 0
            for j in bits(u):
                old_coeff ^= trows[j]
            for t in test_vectors:
                assert (u & syndrome(t)).bit_count() % 2 == (old_coeff & t).bit_count() % 2

    # Eight actual CNOT layers, including all copies in parallel.
    layers = []
    hardware_edges = set()
    for tag, rows, centers in [('X', xs, centers_x), ('Z', zs, centers_z)]:
        scheduled = set()
        for dx, dy in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
            sites, gates = set(), []
            for c, row in zip(centers, rows):
                for j in bits(row):
                    if (data[j][0]-c[0], data[j][1]-c[1]) == (dx, dy):
                        assert c not in sites and data[j] not in sites
                        sites.update((c, data[j]))
                        gates.append([c, data[j]] if tag == 'X' else [data[j], c])
                        hardware_edges.add(tuple(sorted((c, data[j]))))
                        scheduled.add((c, j))
            layers.append(dict(type=tag, direction=[dx, dy], gates=gates))
        assert len(scheduled) == sum(row.bit_count() for row in rows)
    # At a union-of-components cut the intrinsic rank and quantum service vanish,
    # yet global presentation expansion forces listed crossing generators.
    cut_info = None
    if m >= 2:
        U = (1 << (n0*(m//2)))-1
        Uc = ((1 << n)-1) ^ U
        cut_chi = rank([x & U for x in new_xs]) + rank([x & Uc for x in new_xs])-rank(new_xs)
        cut_chi += rank([z & U for z in zs]) + rank([z & Uc for z in zs])-rank(zs)
        crossing = sum(bool(row & U) and bool(row & Uc) for row in listed)
        assert cut_chi == 0 and crossing > 0
        left_sites = {site for j in range(m//2) for site in used_sites
                      if offsets[j][0] <= site[0] < offsets[j][0]+a
                      and offsets[j][1] <= site[1] < offsets[j][1]+a}
        assert not any((u in left_sites) != (v in left_sites) for u, v in hardware_edges)
        cut_info = dict(annuli_on_left=m//2, data_on_left=U.bit_count(), chi=0,
                        listed_crossings=crossing, actual_circuit_crossing_edges=0)
    ratio = Fraction(m*(L+1)**2, n)
    assert Fraction(1, 16) < ratio <= Fraction(1, 6)
    return dict(m=m, L=L, n=n, k=m, d=L+1, dX=base['dx'], dZ=base['dz'],
                rate=str(Fraction(m, n)), kd2_over_n=str(ratio), patch_side=side, N=N,
                active_qubits=2*n-m, idle_qubits=N-(2*n-m), tile_offsets=offsets,
                quantum_depth_upper=13, depth_with_explicit_output_layer_upper=14,
                black_vertices=B, X_rank=rank(new_xs), Z_rank=rank(zs),
                max_weight=weight, max_incidence=incidence,
                expander=cert, black_transform_rows=[hex(t) for t in trows],
                new_black_check_rows=[hex(x) for x in transformed],
                syndrome_test_vector_count=len(test_vectors), CNOT_layers=layers,
                component_cut=cut_info,
                passed=['counts', 'CSS commutation', 'row and column ranks', 'logical distances by primal/dual BFS',
                        'exact external-neighbor spectral certificate', 'triangular syndrome inverse',
                        'actual-support clique blow-up', 'packing', 'CNOT layer disjointness and locality'])


def main():
    assert 1440*5**16 < 8**16  # The exact arithmetic step in the uniform union bound.
    cases = [(1, 1), (2, 1), (3, 1), (5, 1), (16, 1), (2, 2), (3, 2), (2, 3), (5, 2)]
    result = dict(scope='Exact finite diagnostics, not the proof of the infinite family',
                  gadget_checks=gadget_checks(), cases=[])
    for m, L in cases:
        item = packed_case(m, L)
        result['cases'].append(item)
        print(f'm={m}, L={L}: [[{item["n"]},{m},{L+1}]], N={item["N"]}, '
              f'weight={item["max_weight"]}, incidence={item["max_incidence"]}: PASS', flush=True)
    result['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (OUT/'annuli.json').write_text(json.dumps(result, indent=2)+'\n')
    print('Wrote annuli.json after all nine checks passed.', flush=True)


if __name__ == '__main__':
    main()
