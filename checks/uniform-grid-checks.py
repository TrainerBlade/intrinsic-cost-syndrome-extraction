"""Independent finite diagnostics for the retained compiler identities and constants.

These checks accompany the all-size proof; they do not certify an asymptotic theorem.
"""
from collections import deque
from itertools import combinations, product
import json
from pathlib import Path
import numpy as np

ports = {'N': (0, 2), 'E': (2, 3), 'S': (3, 2), 'W': (2, 0), 'T': (0, 1)}
vertices = {(r, c) for r in range(4) for c in range(4)} - {(0, 0)}

def path(a, b):
    queue = deque([[a]])
    seen = {a}
    while queue:
        route = queue.popleft()
        if route[-1] == b:
            return route
        r, c = route[-1]
        for v in [(r-1,c), (r+1,c), (r,c-1), (r,c+1)]:
            if v in vertices and v not in seen:
                seen.add(v)
                queue.append(route+[v])
    raise AssertionError('not connected')

# Conjugating a local CNOT by the temporary SWAP permutation acts only on
# the two chosen ports. This is an operator statement on arbitrary spectators.
max_distance = 0
for a, b in combinations(ports.values(), 2):
    route = path(a, b)
    max_distance = max(max_distance, len(route)-1)
    labels = {v: v for v in vertices}
    swaps = list(zip(route[:-2], route[1:-1]))
    for x,y in swaps:
        labels[x], labels[y] = labels[y], labels[x]
    assert labels[route[-2]] == a and labels[b] == b
    for x,y in reversed(swaps):
        labels[x], labels[y] = labels[y], labels[x]
    assert all(k == v for k,v in labels.items())
assert max_distance == 4

I=np.eye(2,dtype=complex)
X=np.array([[0,1],[1,0]],dtype=complex)
Z=np.diag([1,-1]).astype(complex)
H=np.array([[1,1],[1,-1]],dtype=complex)/np.sqrt(2)

def local(op, q, n=4):
    out=np.ones((1,1),dtype=complex)
    for j in range(n): out=np.kron(out,op if j==q else I)
    return out

def cx(c,t,n=4):
    out=np.zeros((2**n,2**n),dtype=complex)
    for i in range(2**n):
        j=i^(1<<(n-1-t)) if ((i>>(n-1-c))&1) else i
        out[j,i]=1
    return out

# Qubit order c,a,b,t; input is |data_ct> tensor a Bell pair on a,b.
embed=np.zeros((16,4),dtype=complex)
for c,t in product(range(2),repeat=2):
    for e in range(2): embed[8*c+4*e+2*e+t,2*c+t]=1/np.sqrt(2)
remote_error=0.0
for m,k in product(range(2),repeat=2):
    zm=local((I+(-1)**m*Z)/2,1)
    xk=local((I+(-1)**k*X)/2,2)
    state=local(Z if k else I,0)@xk@cx(2,3)@local(X if m else I,2)@zm@cx(0,1)@embed
    # Contract measured registers against their observed eigenstates.
    braa=np.eye(2)[m]
    brab=np.array([1,(-1)**k])/np.sqrt(2)
    kraus=np.einsum('a,b,cabti->cti',braa,brab,state.reshape(2,2,2,2,4)).reshape(4,4)
    remote_error=max(remote_error,float(np.max(np.abs(kraus-cx(0,1,2)/2))))
assert remote_error<1e-14

# All signed Pauli checks through weight three: gather/read/uncompute has
# exactly the intended projector (and therefore preserves any reference).
Y=np.array([[0,-1j],[1j,0]])
pivot_cases=0
for n in range(1,4):
    for letters in product('XYZ',repeat=n):
        B=np.ones((1,1),dtype=complex)
        P=np.ones((1,1),dtype=complex)
        for letter in letters:
            # B^dagger Z B = P for the selected one-qubit change of basis.
            b={'X':H,'Y':H@np.diag([1,-1j]),'Z':I}[letter]
            B=np.kron(B,b)
            P=np.kron(P,{'X':X,'Y':Y,'Z':Z}[letter])
        U=B
        for j in range(1,n): U=cx(j,0,n)@U
        for sign,raw in product([1,-1],range(2)):
            result=raw^(sign==-1)
            kraus=U.conj().T@local((I+(-1)**raw*Z)/2,0,n)@U
            expected=(np.eye(2**n)+(-1)**result*sign*P)/2
            assert np.max(np.abs(kraus-expected))<1e-14
            pivot_cases+=1

# Rounding and switching-regime estimates for an exhaustive finite range.
rounding_cases=0
for L in range(1,161):
    q=L//4
    for n in range(1,L*L+1):
        if q*q<n:
            assert L <= 64*n/L
        else:
            h=(n+q-1)//q
            assert h <= 8*n/L+1
        rounding_cases+=1

result={
    'port_pairs':10,
    'max_ancilla_port_distance':max_distance,
    'remote_cnot_branches':4,
    'remote_cnot_max_entry_error':remote_error,
    'signed_pivot_projector_cases':pivot_cases,
    'width_rounding_cases':rounding_cases,
    'all_checks_passed':True,
    'scope':'Finite algebra/routing diagnostics; the manuscript retains the general proofs.'
}
Path(__file__).with_name('uniform-grid-checks.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
