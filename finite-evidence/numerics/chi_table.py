#!/usr/bin/env python3
"""Offline, reproducible audit of the supplied chi table.

Run: python3 chi_table.py [--quick]
Requires NumPy. Full run preserves the supplied annealing RNG sequence,
temperatures, iteration counts and seeds. --quick omits annealing.
All reported witnesses are independently checked by dense GF(2) elimination.
No distance search is performed for BB or mitten codes: their d labels are
source-reported metadata, not a conclusion of this calculation.
"""
import argparse
from collections import deque
import hashlib
import itertools
import json
import math
from pathlib import Path
import platform
import random
import time

import numpy as np

ROOT = Path(__file__).resolve().parent
INPUT = ROOT / "data"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rank_bits(rows):
    pivots = {}
    for v in rows:
        v = int(v)
        if v < 0:
            raise ValueError("GF(2) bit rows must be nonnegative")
        while v:
            h = v.bit_length() - 1
            if h in pivots:
                v ^= pivots[h]
            else:
                pivots[h] = v
                break
    return len(pivots)


def rank_dense(matrix):
    """Independent implementation: left-to-right column pivots, dense arrays."""
    raw = np.asarray(matrix)
    if raw.ndim != 2 or not np.all((raw == 0) | (raw == 1)):
        raise ValueError("Expected binary matrix")
    a = np.array(raw, dtype=np.uint8, copy=True)
    r = 0
    for c in range(a.shape[1]):
        if r == a.shape[0]:
            break
        nz = np.flatnonzero(a[r:, c])
        if not len(nz):
            continue
        p = r + int(nz[0])
        a[[r, p]] = a[[p, r]]
        targets = np.flatnonzero(a[r + 1:, c]) + r + 1
        a[targets] ^= a[r]
        r += 1
    return r


def tobits(row):
    return sum(int(v) << i for i, v in enumerate(row))


class Code:
    def __init__(self, name, n, rows, definition, source_distance):
        if not isinstance(n, int) or n <= 0:
            raise ValueError("n must be a positive integer")
        self.name, self.n, self.rows = name, n, list(rows)
        self.allbits = (1 << n) - 1
        if any(x < 0 or z < 0 or x > self.allbits or z > self.allbits for x, z in rows):
            raise ValueError("Row outside the n-qubit register")
        self.H = np.array([[((x >> j) & 1) for j in range(n)] + [((z >> j) & 1) for j in range(n)] for x, z in rows], dtype=np.uint8)
        self.full = rank_bits([x | (z << n) for x, z in rows])
        assert self.full == rank_dense(self.H)
        symplectic = (self.H[:, :n] @ self.H[:, n:].T) ^ (self.H[:, n:] @ self.H[:, :n].T)
        assert not np.any(symplectic & 1), "Noncommuting stabilizers"
        assert all(((x & zz).bit_count() + (z & xx).bit_count()) % 2 == 0 for x, z in rows for xx, zz in rows)
        assert self.full <= n
        assert all(not (x and z) for x, z in rows), "These examples must be CSS"
        self.hx = np.array([[((x >> j) & 1) for j in range(n)] for x, z in rows if x], dtype=np.uint8).reshape((-1, n))
        self.hz = np.array([[((z >> j) & 1) for j in range(n)] for x, z in rows if z], dtype=np.uint8).reshape((-1, n))
        self.meta = dict(name=name, n=n, k=n-self.full, stabilizer_rank=self.full,
                         rank_Hx=rank_dense(self.hx), rank_Hz=rank_dense(self.hz),
                         check_rows=len(rows), commuting=True, definition=definition,
                         distance=dict(value=source_distance, status="source-reported; not recomputed"))

    def chi(self, mask):
        if mask < 0 or mask > self.allbits:
            raise ValueError("Cut mask outside register")
        def r(m):
            return rank_bits([(x & m) | ((z & m) << self.n) for x, z in self.rows])
        return r(mask) + r(self.allbits ^ mask) - self.full

    def witness(self, mask, label):
        u = [i for i in range(self.n) if (mask >> i) & 1]
        v = [i for i in range(self.n) if not (mask >> i) & 1]
        ru = rank_dense(self.H[:, u + [self.n + i for i in u]])
        rv = rank_dense(self.H[:, v + [self.n + i for i in v]])
        value = self.chi(mask)
        assert value == ru + rv - self.full
        assert value == self.chi(self.allbits ^ mask)
        assert 0 <= value <= 2 * min(len(u), len(v))
        return dict(label=label, mask_hex=hex(mask), qubits=u, size=len(u), complement_size=len(v),
                    rank_U=ru, rank_complement=rv, rank_full=self.full, chi=value,
                    independent_dense_rank_verified=True)

    def save_matrices(self):
        out = {}
        for key, matrix in (("Hx", self.hx), ("Hz", self.hz)):
            path = INPUT / (self.name + "-" + key + ".npy")
            assert np.array_equal(np.load(path, allow_pickle=False), matrix), path
            out[key] = dict(file=str(path.relative_to(ROOT)), sha256=sha256(path), shape=list(matrix.shape), dtype=str(matrix.dtype))
        self.meta["matrices"] = out


def surface(d):
    rows = []
    for i in range(d + 1):
        for j in range(d + 1):
            qs = [r*d+c for r in (i-1, i) for c in (j-1, j) if 0 <= r < d and 0 <= c < d]
            x_type = (i+j) % 2 == 0
            if len(qs) == 2:
                if x_type and i not in (0, d):
                    continue
                if not x_type and j not in (0, d):
                    continue
            elif len(qs) != 4:
                continue
            bits = sum(1 << q for q in qs)
            rows.append((bits, 0) if x_type else (0, bits))
    return Code("surface-" + str(d), d*d, rows, dict(family="rotated square surface", d=d, qubit_order="q(r,c)=r*d+c", check_centers="i,j=0,...,d; X iff i+j even; X boundary checks only top/bottom, Z only left/right"), d)


def bb(name, l, m, A, B, distance):
    N = l*m
    idx = lambda i,j: (i % l)*m + (j % m)
    rows = []
    for i in range(l):
        for j in range(m):
            x = 0
            for a,b in A:
                x ^= 1 << idx(i+a, j+b)
            for a,b in B:
                x ^= 1 << (N + idx(i+a, j+b))
            rows.append((x, 0))
    for i in range(l):
        for j in range(m):
            z = 0
            for a,b in B:
                z ^= 1 << idx(i-a, j-b)
            for a,b in A:
                z ^= 1 << (N + idx(i-a, j-b))
            rows.append((0, z))
    return Code(name, 2*N, rows, dict(family="bivariate bicycle", l=l, m=m, A=A, B=B, matrices="Hx=[A|B]; Hz=[B^T|A^T] over GF(2)", qubit_order="block*l*m + i*m+j; x increments i, y increments j"), distance)


def mitten():
    provenance = json.loads((INPUT / "provenance.json").read_text())
    mats = {}
    for key in ("Hx", "Hz"):
        entry = provenance["files"][key]
        path = INPUT / entry["file"]
        assert sha256(path) == entry["sha256"]
        mats[key] = np.load(path, allow_pickle=False)
        assert mats[key].ndim == 2 and np.all((mats[key] == 0) | (mats[key] == 1))
    assert mats["Hx"].shape[1] == mats["Hz"].shape[1] == 150
    x,z=mats["Hx"],mats["Hz"]
    block=lambda a,i,j:a[30*i:30*(i+1),30*j:30*(j+1)]
    assert x.shape==z.shape==(60,150)
    patterns={"Hx":[[3,0,3,0,3],[0,3,0,3,3]],"Hz":[[3,3,0,0,3],[0,0,3,3,3]]}
    for key, matrix in mats.items():
        for i in range(2):
            for j in range(5):
                assert np.all(block(matrix,i,j).sum(axis=1)==patterns[key][i][j])
    for a,b in [(block(x,0,0),block(x,1,1)),(block(x,0,2),block(x,1,3)),
                (block(z,0,0),block(z,1,2)),(block(z,0,1),block(z,1,3)),
                (block(x,0,4),block(z,0,0).T),(block(x,1,4),block(z,0,1).T),
                (block(z,0,4),block(x,0,0).T),(block(z,1,4),block(x,0,2).T)]:
        assert np.array_equal(a,b)
    rows = [(tobits(r),0) for r in x] + [(0,tobits(r)) for r in z]
    return Code("mitten-150", 150, rows, dict(family="mitten", repository=provenance["repository"], commit=provenance["commit"], original_inputs=provenance["files"], qubit_order="Unchanged repository columns; consecutive groups of 30 are D1,...,D5 in paper Eq. (2)", block_row_weights=patterns, Eq2_repeated_and_transpose_blocks_verified=True), 10)


def surface_distance_certificate(code, d):
    """Certify d via the two syndrome graphs and a boundary parity functional.

    A nontrivial CSS logical is an even subgraph with odd boundary parity.
    Its support contains a boundary-to-boundary path. The stabilizer subspace
    equals the kernel of this functional inside the syndrome kernel because
    k=1 and a path with odd parity exists. Thus shortest path is exact distance.
    """
    assert code.n - rank_dense(code.hx) - rank_dense(code.hz) == 1
    cert = {}
    for sector, checks, stabilizers, axis in (("Z",code.hx,code.hz,1),("X",code.hz,code.hx,0)):
        count = len(checks)
        b0,b1 = count,count+1
        adjacency = [[] for _ in range(count+2)]
        functional = np.zeros(code.n, dtype=np.uint8)
        for q in range(code.n):
            endpoints = list(map(int, np.flatnonzero(checks[:,q])))
            assert len(endpoints) in (1,2)
            if len(endpoints) == 1:
                coordinate = divmod(q,d)[axis]
                assert coordinate in (0,d-1)
                endpoints.append(b0 if coordinate == 0 else b1)
                functional[q] = int(coordinate == 0)
            a,b = endpoints
            adjacency[a].append((b,q));adjacency[b].append((a,q))
        assert not np.any((stabilizers @ functional) & 1)
        queue = deque([b0]); previous = {b0: None}
        while queue and b1 not in previous:
            a = queue.popleft()
            for b,q in adjacency[a]:
                if b not in previous:
                    previous[b]=(a,q);queue.append(b)
        assert b1 in previous
        path = [];vertex=b1
        while previous[vertex] is not None:
            vertex,q=previous[vertex];path.append(q)
        vec=np.zeros(code.n,dtype=np.uint8);vec[path]=1
        assert not np.any((checks @ vec) & 1)
        assert int(functional @ vec) % 2 == 1
        assert rank_dense(np.vstack((stabilizers,vec))) == rank_dense(stabilizers)+1
        assert len(path) == d
        cert[sector] = dict(shortest_boundary_path_length=len(path), logical_qubits=sorted(path), boundary_parity_support=np.flatnonzero(functional).tolist(), kernel_dimension=code.n-rank_dense(checks), stabilizer_dimension=rank_dense(stabilizers), quotient_dimension=1)
    return dict(certified_distance=d, method="syndrome graph shortest paths plus boundary-parity/rank certificate", sectors=cert)


def anneal(code, size, iters, T0, T1, seed):
    if not 0 < size < code.n or iters <= 0 or min(T0,T1) <= 0:
        raise ValueError("Invalid annealing parameters")
    rnd = random.Random(seed)
    mask = sum(1 << t for t in rnd.sample(range(code.n), size))
    ins = [t for t in range(code.n) if (mask >> t) & 1]
    outs = [t for t in range(code.n) if not (mask >> t) & 1]
    initial_mask = best_mask = mask
    cur = best = code.chi(mask)
    best_step = -1
    for it in range(iters):
        # Deliberately preserve the supplied schedule, whose last T exceeds T1.
        T = T0 * (T1/T0) ** (it/iters)
        ai,bi = rnd.randrange(len(ins)),rnd.randrange(len(outs))
        a,b=ins[ai],outs[bi]
        new=mask ^ (1<<a) ^ (1<<b)
        c=code.chi(new)
        if c <= cur or rnd.random() < math.exp(-(c-cur)/T):
            mask,cur=new,c
            ins[ai],outs[bi]=b,a
            if c < best:
                best,best_mask,best_step=c,mask,it
    assert code.chi(best_mask) == best
    return dict(seed=seed, size=size, iterations=iters, T0=T0, T1=T1,
                schedule="T(it)=T0*(T1/T0)**(it/iterations), it=0,...,iterations-1",
                best_step_zero_based=best_step,
                initial=code.witness(initial_mask,"initial"),
                best=code.witness(best_mask,"best; first strict improvement retained"),
                final=code.witness(mask,"final"))


def gross_hardware(code, l=12, m=6):
    """Listed-check Tanner hardware, one ancillary qubit per listed row."""
    n,N=code.n,l*m
    left=set(q for q in range(n) if (q%N)//m < l//2)
    left.update(n+a for a in range(len(code.rows)) if (a%N)//m < l//2)
    edges=[]
    for a,(x,z) in enumerate(code.rows):
        bits=x|z
        for q in range(n):
            if (bits>>q)&1 and ((q in left) != (n+a in left)):
                edge=(q,n+a) if q in left else (n+a,q)
                edges.append(edge)
    adjacency={}
    for a,b in edges:
        adjacency.setdefault(a,[]).append(b)
    matching={}
    def augment(a,seen):
        for b in adjacency.get(a,[]):
            if b in seen:
                continue
            seen.add(b)
            if b not in matching or augment(matching[b],seen):
                matching[b]=a;return True
        return False
    for a in sorted(adjacency):
        augment(a,set())
    assert len(matching)==72 and len(edges)==144
    # Minimum vertex cover from alternating paths certifies optimality.
    matched_left=set(matching.values());reachable_left=set(adjacency)-matched_left
    reachable_right=set();queue=deque(reachable_left)
    while queue:
        a=queue.popleft()
        for b in adjacency.get(a,[]):
            if matching.get(b)==a or b in reachable_right:
                continue
            reachable_right.add(b)
            if b in matching and matching[b] not in reachable_left:
                reachable_left.add(matching[b]);queue.append(matching[b])
    cover=(set(adjacency)-reachable_left)|reachable_right
    assert len(cover)==len(matching) and all(a in cover or b in cover for a,b in edges)
    return dict(architecture="Tanner incidence graph of all listed CSS rows, with one ancilla per row", numbering="data 0..n-1; check-row ancilla n+a", vertices=n+len(code.rows), cut_left=sorted(left), crossing_edges=edges, crossing_edge_count=len(edges), crossing_maximum_matching_size=len(matching), maximum_matching=sorted((a,b) for b,a in matching.items()), minimum_vertex_cover=sorted(cover), native_schedule_claim="No native circuit schedule checked here")


def regression_checks():
    rng=random.Random(20260927)
    count=0
    for nrows in (0,1,4,20):
        for ncols in (0,1,5,33):
            for _ in range(8):
                a=np.array([[rng.randrange(2) for _ in range(ncols)] for _ in range(nrows)],dtype=np.uint8).reshape(nrows,ncols)
                assert rank_bits([tobits(row) for row in a]) == rank_dense(a)
                count+=1
    # Repeated polynomial terms cancel in GF(2); OR does not implement this.
    fixed=bb("collision-regression",2,2,[(0,0),(2,0)],[(0,1)],0)
    # On the 2x2 torus the two A terms coincide. B has one shift in y.
    # Thus the X rows occupy only the right block and Z only the left.
    expected = [(1 << (4 + (i ^ 1)), 0) for i in range(4)]
    expected += [(0, 1 << (i ^ 1)) for i in range(4)]
    assert fixed.rows == expected
    return dict(random_rank_matrices_verified=count, repeated_monomial_XOR_regression=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick",action="store_true",help="verify exact cuts and matrices, omit annealing")
    args=parser.parse_args()
    started=time.time()
    codes=[surface(12),bb("gross",12,6,[(3,0),(0,1),(0,2)],[(0,3),(1,0),(2,0)],12),bb("two-gross",12,12,[(3,0),(0,2),(0,7)],[(0,3),(1,0),(2,0)],18),mitten()]
    schedules=[(4,30000,3.0),(6,40000,3.0),(3,30000,4.0),(4,60000,4.0)]
    report=dict(schema_version=1, script_sha256=sha256(Path(__file__)), python=platform.python_version(), numpy=np.__version__, quick=args.quick, provenance=json.loads((INPUT/"provenance.json").read_text()), regression_checks=regression_checks(), codes=[])
    report["surface_even_odd_checks"]=[]
    for d in range(2,16):
        code=surface(d)
        cert=surface_distance_certificate(code,d)
        report["surface_even_odd_checks"].append(dict(d=d,n=code.n,k=code.n-code.full,commuting=True,certified_distance=cert["certified_distance"]))
    for index,(code,(runs,iters,T0)) in enumerate(zip(codes,schedules)):
        code.save_matrices()
        if index==0:
            masks=[("straight rows r<6",sum(1<<(r*12+c) for r in range(6) for c in range(12)))]
            code.meta["distance"]={"value":12,"status":"independently certified for this constructed matrix", "certificate":surface_distance_certificate(code,12)}
        elif index in (1,2):
            l,m=12,(6 if index==1 else 12);N=l*m
            masks=[("both blocks, i<6",sum((1<<(i*m+j)) | (1<<(N+i*m+j)) for i in range(6) for j in range(m)))]
        else:
            masks=[("groups "+str(a)+","+str(b),sum(1<<q for block in (a,b) for q in range(30*block,30*(block+1)))) for a,b in itertools.combinations(range(5),2)]
        natural=[code.witness(mask,label) for label,mask in masks]
        entry=dict(**code.meta,natural_cuts=natural,natural_minimum=min(natural,key=lambda x:x["chi"]),annealing=[])
        rng=random.Random(314159+index)
        for _ in range(24):
            mask=rng.getrandbits(code.n)
            code.witness(mask,"independent random rank cross-check")
        entry["additional_random_cut_rank_checks"]=24
        # Test both trivial cut corner cases explicitly.
        assert code.witness(0,"empty")["chi"]==code.witness(code.allbits,"full")["chi"]==0
        if index==1:
            entry["specified_hardware_cut"]=gross_hardware(code)
        if not args.quick:
            for seed in range(runs):
                result=anneal(code,code.n//2,iters,T0,0.05,seed)
                entry["annealing"].append(result)
                print(code.name,"seed",seed,"best",result["best"]["chi"],flush=True)
            best=min((r["best"] for r in entry["annealing"]),key=lambda x:x["chi"])
            entry["annealed_minimum"]=best
            # Exactly the supplied table policy: include natural cut only for BB.
            entry["supplied_table_policy_minimum"]=min([best]+(natural if index in (1,2) else []),key=lambda x:x["chi"])
            entry["heuristic_not_optimality_certificate"]=True
        report["codes"].append(entry)
        # A checkpoint preserves completed runs if interrupted later.
        (ROOT/("results-quick.json" if args.quick else "results.json")).write_text(json.dumps(report,indent=2)+"\n")
    report["elapsed_seconds"]=round(time.time()-started,3)
    report["expected_supplied_table"]={"surface-12":[11,11],"gross":[60,56],"two-gross":[132,132],"mitten-150":[84,76]}
    if not args.quick:
        report["claimed_table_reproduced"]=all([c["natural_minimum"]["chi"],c["supplied_table_policy_minimum"]["chi"]]==report["expected_supplied_table"][c["name"]] for c in report["codes"])
    (ROOT/("results-quick.json" if args.quick else "results.json")).write_text(json.dumps(report,indent=2)+"\n")
    for c in report["codes"]:
        print(c["name"],"n",c["n"],"k",c["k"],"natural",c["natural_minimum"]["chi"],"annealed",c.get("annealed_minimum",{}).get("chi"),"table",c.get("supplied_table_policy_minimum",{}).get("chi"))
    print("elapsed_seconds",report["elapsed_seconds"])


if __name__ == "__main__":
    main()
