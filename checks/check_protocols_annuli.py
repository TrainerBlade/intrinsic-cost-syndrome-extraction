"""Independent finite identities for the selected manuscript examples (read-only inputs)."""
from pathlib import Path
from itertools import product
import json
import numpy as np
OUT=Path(__file__).resolve().parent

def rank(rows):
    p={}
    for a in rows:
        while a:
            j=a.bit_length()-1
            if j not in p:
                p[j]=a
                break
            a^=p[j]
    return len(p)

def row(i,j,terms):
    return sum(1<<(((i+a)%12)*6+(j+b)%6+off) for off,a,b in terms)
A=[(3,0),(0,1),(0,2)];B=[(0,3),(1,0),(2,0)]
x=[row(i,j,[(0,a,b) for a,b in A]+[(72,a,b) for a,b in B]) for i in range(12) for j in range(6)]
z=[row(i,j,[(0,-a,-b) for a,b in B]+[(72,-a,-b) for a,b in A]) for i in range(12) for j in range(6)]
U=sum(1<<(off+6*i+j) for off in (0,72) for i in range(6) for j in range(6));V=((1<<144)-1)^U
assert all((a&b).bit_count()%2==0 for a in x for b in z)
rows=x+z
sector=[]
for name,rr,drop in [('X',x,{64,65,68,69,70,71}),('Z',z,{46,47,50,51,52,53})]:
    kept=[r for j,r in enumerate(rr) if j not in drop]
    vals={'type':name,'full':rank(rr),'U':rank([r&U for r in rr]),'V':rank([r&V for r in rr]),'retained':rank(kept),'local_U':sum(not r&V for r in kept),'local_V':sum(not r&U for r in kept),'crossing':sum(bool(r&U and r&V) for r in kept)}
    assert vals==dict(type=name,full=66,U=48,V=48,retained=66,local_U=18,local_V=18,crossing=30)
    assert all(rank(kept+[rr[j]])==66 for j in drop)
    assert all(r.bit_count()==6 for r in rr)
    sector.append(vals)
assert max(sum(bool(r&(1<<j)) for r in rows) for j in range(144))==6
cross=sum((r&(V if i//6<6 else U)).bit_count() for rr in (x,z) for i,r in enumerate(rr))
assert cross==144
# Distinct stabilizer rows of opposite Pauli types have separate binary coordinates.
S=x+[r<<144 for r in z]
S_U=U|(U<<144);S_V=V|(V<<144)
assert rank(S)==132 and rank([r&S_U for r in S])==rank([r&S_V for r in S])==96
# An explicit signed, non-CSS, nonzero-logical-dimension projector resource.
I=np.eye(2,dtype=complex);X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]],complex);Z=np.diag([1,-1]).astype(complex)
def kron(xs):
    out=np.array([[1]],complex)
    for a in xs:out=np.kron(out,a)
    return out
G=[-kron([X,Y,I]),kron([Y,X,I])];d=8;q=2
Pis={s:(np.eye(d)+(-1)**s[0]*G[0])@(np.eye(d)+(-1)**s[1]*G[1])/4 for s in product(range(2),repeat=2)}
Pi=Pis[(0,0)];C=Pi/np.sqrt(q)
assert np.isclose(np.linalg.norm(C),1)
counts={s:0 for s in Pis};err=0.;two_copy=0.
for ops in product([I,X,Y,Z],repeat=3):
    P=kron(ops)
    s=tuple(int(np.linalg.norm(P@g-g@P)>1e-8) for g in G)
    # Bell bra has entries P[r,a]/sqrt(d), with actual-input index a.
    K=np.einsum('or,ra->oa',C,P/np.sqrt(d))
    err=max(err,float(np.max(np.abs(P.conj().T@K-Pis[s]/np.sqrt(d*q)))))
    v=Pis[s].reshape(-1)/np.sqrt(q)
    two_copy=max(two_copy,float(np.max(np.abs(np.kron(P,P.conj())@v-C.reshape(-1)))))
    counts[s]+=1
assert err<1e-12 and two_copy<1e-12 and set(counts.values())=={d*q}
# Annular packing and exact rate-distance inequalities across selected regimes.
ann=[]
for m in [1,2,3,4,5,10,100,1001]:
    for L in [1,2,3,10,100]:
        a=6*L+1;n=m*(16*L*L+8*L);qq=int(np.ceil(np.sqrt(m)));N=qq*qq*a*a
        assert qq*qq<=2*m and 2*N<9*n
        assert 16*m*(L+1)**2>n and 6*m*(L+1)**2<=n
        ann.append([m,L,n,m,L+1,N])
result={'gross':{'sectors':sector,'crossing_incidences':cross,'chi':60,'signed_recovery':'Within each pure-X or pure-Z sector, products have no sign offset.'},'projector_resource':{'n':3,'k':1,'signed_generators':['-XYI','YXI'],'bell_outcomes':64,'outcomes_per_syndrome':16,'maximum_injection_error':err,'maximum_two_copy_error':two_copy},'annular_parameter_cases':len(ann),'status':'PASS'}
(OUT/'protocols-annuli-checks.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
