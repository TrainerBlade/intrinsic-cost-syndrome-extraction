"""Check finite stabilizer instruments, local resources and fidelity bounds."""
from pathlib import Path
from itertools import combinations, product
import hashlib
import json
import math
import time
import numpy as np

OUT=Path(__file__).resolve().parent
RNG=np.random.default_rng(27092026)
I=np.eye(2,dtype=complex)
P=[I,np.array([[0,1],[1,0]],complex),np.diag([1,-1]),np.array([[0,-1j],[1j,0]],complex)]

def span(basis):
    s={0}
    for v in basis:s|={w^v for w in tuple(s)}
    return frozenset(s)

def symp(v,w,n):
    mask=(1<<n)-1
    return (((v&mask)&(w>>n)).bit_count()+((w&mask)&(v>>n)).bit_count())%2

def independent_basis(s):
    b=[];present={0}
    for v in sorted(s):
        if v not in present:b.append(v);present=span(b)
    return b

def all_isotropic(n):
    levels=[{frozenset([0])}]
    for r in range(n):
        nxt=set()
        for s in levels[-1]:
            basis=independent_basis(s)
            for v in range(1,1<<(2*n)):
                if v not in s and all(symp(v,w,n)==0 for w in basis):nxt.add(s|{w^v for w in s})
        levels.append(nxt)
    return [s for level in levels for s in sorted(level,key=lambda t:tuple(sorted(t)))],list(map(len,levels))

def pauli(v,n):
    ans=np.ones((1,1),complex)
    for q in range(n):ans=np.kron(ans,P[((v>>q)&1)+2*((v>>(n+q))&1)])
    return ans

def restriction(v,u,n):
    return (v&u)|((v>>n&u)<<n)

def chi_details(s,u,n):
    v=((1<<n)-1)^u;r=int(math.log2(len(s)))
    a=int(math.log2(sum(restriction(w,v,n)==0 for w in s)))
    b=int(math.log2(sum(restriction(w,u,n)==0 for w in s)))
    pu=int(math.log2(len({restriction(w,u,n) for w in s})))
    pv=int(math.log2(len({restriction(w,v,n) for w in s})))
    assert r-a-b==pu+pv-r
    return r-a-b,a,b,pu,pv

def partial(a,u,n):
    left=[q for q in range(n) if u>>q&1];right=[q for q in range(n) if not u>>q&1]
    axes=left+right+[n+q for q in left]+[n+q for q in right]
    t=a.reshape([2]*(2*n)).transpose(axes).reshape(1<<len(left),1<<len(right),1<<len(left),1<<len(right))
    return np.trace(t,axis1=1,axis2=3)

def entropy(a):
    ev=np.linalg.eigvalsh(a);ev=ev[ev>1e-12]
    return float(-np.sum(ev*np.log2(ev)))

def op_spectrum(a,u,n):
    left=[q for q in range(n) if u>>q&1];right=[q for q in range(n) if not u>>q&1]
    axes=left+[n+q for q in left]+right+[n+q for q in right]
    mat=a.reshape([2]*(2*n)).transpose(axes).reshape(4**len(left),4**len(right))
    return np.linalg.svd(mat,compute_uv=False)

def projector(basis,signs,n):
    a=np.eye(1<<n,dtype=complex)
    for v,s in zip(basis,signs):a=a@(np.eye(1<<n)+s*pauli(v,n))/2
    return a

def fidelity(a,b):
    ev,v=np.linalg.eigh(b);sq=(v*np.sqrt(np.maximum(ev,0)))@v.conj().T
    ev=np.linalg.eigvalsh(sq@a@sq)
    return float(np.sum(np.sqrt(np.maximum(ev,0)))**2)

def normalize(v):return v/np.linalg.norm(v)

def main():
    start=time.time();report={"seed":27092026,"spaces":{},"counts":{},"maximum_error":0.0}
    counts={k:0 for k in ["code_cut_identities","basis_minimizations","syndrome_cut_spectra","correctable_pure_state_marginals","submodular_pairs","dephasing_coefficient_ranks"]}
    for n in (1,2,3):
        spaces,levels=all_isotropic(n);report['spaces'][str(n)]=levels
        for s in spaces:
            basis=independent_basis(s);r=len(basis)
            details=[chi_details(s,u,n) for u in range(1<<n)]
            # Enumerate every unordered basis, not just an optimizing construction.
            bases=[b for b in combinations(sorted(s-{0}),r) if span(b)==s]
            for u,(c,a,b,pu,pv) in enumerate(details):
                comp=((1<<n)-1)^u
                minimum=min(sum(restriction(w,u,n)!=0 and restriction(w,comp,n)!=0 for w in bs) for bs in bases)
                assert minimum==c;counts['basis_minimizations']+=1
                assert 0<=c<=min(r,2*u.bit_count(),2*(n-u.bit_count()))
                assert c==details[comp][0]
                # Independent real rank of the Pauli-conjugation coefficient table.
                l=sorted({restriction(w,u,n) for w in s});rr=sorted({restriction(w,comp,n) for w in s})
                mat=np.array([[int(x^y in s) for y in rr] for x in l],float)
                assert np.linalg.matrix_rank(mat)==2**c
                counts['dephasing_coefficient_ranks']+=1
            for u,v in product(range(1<<n),repeat=2):
                assert details[u][0]+details[v][0]>=details[u|v][0]+details[u&v][0]
                counts['submodular_pairs']+=1
            for signs in product((1,-1),repeat=r):
                a=projector(basis,signs,n);trace=float(np.trace(a).real)
                assert abs(trace-2**(n-r))<1e-10 and np.max(abs(a@a-a))<1e-10
                omega=a/trace
                for u,(c,local,other,pu,pv) in enumerate(details):
                    sv=op_spectrum(a/np.sqrt(trace),u,n);sv=sv[sv>1e-10]
                    error=max(abs(sv-2**(-c/2)))
                    assert len(sv)==2**c and error<1e-10
                    report['maximum_error']=max(report['maximum_error'],float(error));counts['syndrome_cut_spectra']+=1
                    if all(x==1 for x in signs):
                        ou=partial(omega,u,n);ov=partial(omega,((1<<n)-1)^u,n)
                        assert abs(entropy(ou)-(u.bit_count()-local))<1e-10
                        assert abs(entropy(ou)+entropy(ov)-(n-r)-c)<1e-10
                        counts['code_cut_identities']+=1
                        # Correctability checked directly by centralizer enumeration.
                        supported=[w for w in range(1<<(2*n)) if restriction(w,((1<<n)-1)^u,n)==0]
                        normalizer={w for w in supported if all(symp(w,g,n)==0 for g in basis)}
                        local_s={w for w in s if w in supported}
                        correctable=normalizer==local_s
                        assert correctable==(2*u.bit_count()-pu==local)
                        if correctable:
                            assert c==2*(u.bit_count()-local)
                            eig,vec=np.linalg.eigh(a);encoding=vec[:,eig>0.5]
                            for _ in range(2):
                                psi=normalize(encoding@(RNG.normal(size=encoding.shape[1])+1j*RNG.normal(size=encoding.shape[1])))
                                assert np.max(abs(partial(np.outer(psi,psi.conj()),u,n)-ou))<1e-10
                                counts['correctable_pure_state_marginals']+=1
    # Four-qubit [[4,2,2]]: non-stabilizer logical superpositions, all singletons.
    n=4;basis=[15,15<<4];a=projector(basis,[1,1],n);ev,v=np.linalg.eigh(a);enc=v[:,ev>0.5]
    for _ in range(100):
        psi=normalize(enc@(RNG.normal(size=4)+1j*RNG.normal(size=4)))
        for q in range(4):assert np.max(abs(partial(np.outer(psi,psi.conj()),1<<q,n)-I/2))<1e-10
    report['four_qubit_code_random_marginals']=400
    path_checks=0
    for k in range(1,6):
        n=k+1
        star=[((1<<0)|(1<<j))<<n for j in range(1,k+1)]
        path=[((1<<(j-1))|(1<<j))<<n for j in range(1,k+1)]
        assert span(star)==span(path)
        for signs in product((1,-1),repeat=k):
            cumulative=[];value=1
            for sign in signs:value*=sign;cumulative.append(value)
            assert np.max(abs(projector(path,signs,n)-projector(star,cumulative,n)))<1e-12
            path_checks+=1
    report['star_path_equal_joint_projector_checks']=path_checks
    # Primitive OSRs tested directly by reshuffling, independently of expansions.
    cnot=np.array([[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]],complex)
    cz=np.diag([1,1,1,-1]);swap=np.array([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]],complex)
    bell=projector([3,12],[1,1],2);parity=projector([12],[1],2)
    prim={"CNOT":cnot,"CZ":cz,"SWAP":swap,"ZZ_projector":parity,"Bell_projector":bell}
    report['primitive_OSR']={k:int(np.sum(op_spectrum(v,1,2)>1e-10)) for k,v in prim.items()}
    assert report['primitive_OSR']==dict(CNOT=2,CZ=2,SWAP=4,ZZ_projector=2,Bell_projector=4)
    # Arbitrary two-qubit Kraus factors on data qubits with local spectators.
    for _ in range(500):
        rank=int(RNG.integers(1,5));x=RNG.normal(size=(4,rank))+1j*RNG.normal(size=(4,rank));y=RNG.normal(size=(rank,4))+1j*RNG.normal(size=(rank,4));v=normalize(x@y)
        terms=int(RNG.integers(1,5));k=sum(np.kron(RNG.normal(size=(2,2))+1j*RNG.normal(size=(2,2)),RNG.normal(size=(2,2))+1j*RNG.normal(size=(2,2))) for _ in range(terms))
        out=np.einsum('abcd,csdt->asbt',k.reshape(2,2,2,2),v.reshape(2,2,2,2)).reshape(4,4)
        assert np.linalg.matrix_rank(out)<=np.linalg.matrix_rank(v)*np.sum(op_spectrum(k,1,2)>1e-10)
    report['random_Kraus_growth_checks']=500
    # Exact parity extraction: reset a mixed local ancilla, then two CNOTs,
    # one crossing; hidden initial/reset indices produce scalar projectors.
    eye=np.eye(8, dtype=complex)
    def cnot3(control,target):
        out=np.zeros((8,8),complex)
        for j in range(8):out[j^((1<<(2-target)) if (j>>(2-control))&1 else 0),j]=1
        return out
    unit=cnot3(1,2)@cnot3(0,2)
    injection=lambda bit:np.kron(np.eye(4),I[:,bit:bit+1])
    check=0
    for a0,reset,m in product(range(2),repeat=3):
        local=np.outer(I[:,0],I[:,reset]);k=injection(m).conj().T@unit@np.kron(np.eye(4),local)@injection(a0)/np.sqrt(2)
        want=(projector([12],[(-1)**m],2)/np.sqrt(2)) if a0==reset else np.zeros((4,4))
        assert np.max(abs(k-want))<1e-12
        if np.linalg.norm(k)>0:assert np.sum(op_spectrum(k,1,2)>1e-10)==2
        check+=1
    report['mixed_ancilla_fine_Kraus_checks']=check
    # Stress the fixed-interface assumption. One crossing SWAP localizes two
    # crossing Bell pairs; local Bell measurements then yield W*Pi_s, not Pi_s.
    cross_basis=[5,10,5<<4,10<<4]
    cross=projector(cross_basis,[1]*4,4)
    wire_swap=np.zeros((16,16),complex)
    for j in range(16):
        k=j
        if ((j>>2)&1)!=((j>>1)&1):k=j^6
        wire_swap[k,j]=1
    local=wire_swap@cross@wire_swap
    bad_interface=local@wire_swap
    assert np.max(abs(bad_interface-wire_swap@cross))<1e-12
    original_rank=int(np.sum(op_spectrum(cross,3,4)>1e-10))
    permuted_rank=int(np.sum(op_spectrum(bad_interface,3,4)>1e-10))
    assert original_rank==16 and permuted_rank==4
    report['free_output_permutation_counterexample']={"n":4,"U":[0,1],"stabilizers":["X0X2","X1X3","Z0Z2","Z1Z3"],"chi":4,"crossing_SWAP":[1,2],"count_without_restoration":1,"exact_projector_OSR":original_rank,"permuted_output_operator_OSR":permuted_rank,"fixed_interface_restoration_requires_second_crossing_SWAP":True}
    # Forgetting the syndrome changes the task: parity dephasing is shared
    # random local I/Z operations, requiring no crossing quantum primitive.
    pe=projector([12],[1],2);po=projector([12],[-1],2)
    ideal_forgotten=sum(np.outer(p.reshape(-1),p.reshape(-1).conj())/4 for p in (pe,po))
    free_forgotten=sum(np.outer(p.reshape(-1),p.reshape(-1).conj())/8 for p in (np.eye(4),pauli(12,2)))
    assert np.max(abs(ideal_forgotten-free_forgotten))<1e-12
    report['forgotten_syndrome_counterexample']={"S":"<Z0Z1>","chi":1,"crossing_operations":0,"joint_quantum_output_matches_ideal_after_forgetting_syndrome":True}
    # Actual TP, zero-crossing instrument: local Z measurements, correct ZZ
    # label, random XX label. Against complete Bell measurement F=W=1/4.
    targets=[projector([3,12],sign,2).reshape(-1) for sign in product((1,-1),repeat=2)]
    actual=[np.zeros((16,16),complex) for _ in range(4)]
    for a0,b0,xx in product(range(2),repeat=3):
        zpar=(a0+b0)%2;s=2*xx+zpar;local=np.zeros((4,4));local[2*a0+b0,2*a0+b0]=1;vec=local.reshape(-1)
        actual[s]+=np.outer(vec,vec)/8
    sigma=np.zeros((64,64),complex);rho=np.zeros_like(sigma)
    for s,phi in enumerate(targets):sigma[s*16:(s+1)*16,s*16:(s+1)*16]=np.outer(phi,phi.conj())/4;rho[s*16:(s+1)*16,s*16:(s+1)*16]=actual[s]
    F=fidelity(rho,sigma);W=sum(np.vdot(v,actual[s]@v).real for s,v in enumerate(targets))
    assert abs(F-.25)<1e-7 and abs(W-.25)<1e-12
    report['zero_crossing_Bell_test']={"chi":2,"F_squared":F,"W":float(W),"root_fidelity":float(np.sqrt(F)),"violates_formula_if_root_fidelity_substituted":True}
    # Test-distance witness is stronger than a generic squared-fidelity claim.
    modified=sigma.copy();v=targets[0];w=np.kron(np.kron(P[1],I),np.eye(4))@v
    modified[:16,:16]=np.outer(w,w.conj())/4
    delta=.5*np.sum(abs(np.linalg.eigvalsh(modified-sigma)));F=fidelity(modified,sigma);W=sum(np.vdot(v,modified[s*16:(s+1)*16,s*16:(s+1)*16]@v).real for s,v in enumerate(targets))
    assert abs(delta-.25)<1e-10 and abs(F-.5625)<1e-7 and abs(W-.75)<1e-10
    report['trace_witness_vs_fidelity']={"test_trace_distance":float(delta),"squared_F":F,"W":float(W),"not_a_small_diamond_distance_example":True}
    # Random classical-quantum mixtures: direct matrix fidelity vs overlap,
    # moment bounds and strict-complement tail thresholds (including negative).
    for _ in range(1000):
        D=2**int(RNG.integers(0,7));chi=int(round(math.log2(D)));g=RNG.integers(0,6,size=12);q=RNG.dirichlet(np.ones(12));caps=np.minimum(1,np.exp2(2*g-chi));f=RNG.random(12)*caps
        W=float(q@f);p=RNG.dirichlet(np.ones(12));F=float(np.sum(np.sqrt(p*q*f))**2)
        assert F<=W+1e-12
        threshold=(chi-math.log2(2/F))/2
        tail=float(np.sum(q[g>=threshold]));assert tail+1e-12>=F/(2-F)
        assert F<=2**(2*int(max(g))-chi)+1e-12
    report['random_fidelity_moment_tail_checks']=1000
    report['counts']=counts;report['elapsed_seconds']=round(time.time()-start,3)
    report['script_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (OUT/'operational-checks.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
