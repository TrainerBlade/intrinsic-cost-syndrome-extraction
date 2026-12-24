"""Finite weighted-cut search; every retained certificate checked as Fractions."""
from core import *
from fractions import Fraction

def candidate_cuts(hw,n,rows):
    N=hw['N'];full=(1<<N)-1;base=mask(hw['left']);seen=set()
    def add(v):
        v=min(v,full^v)
        if v:seen.add(v)
    if N<=14:
        for v in range(1,1<<(N-1)):add(v)
        return sorted(seen),'all hardware cuts modulo complement'
    add(base)
    for q in range(N):add(base^(1<<q));add(1<<q)
    pa,pb=map(set,zip(*hw['bridges']));left=set(hw['left']);right=set(range(N))-left
    regions=[left-pa,pa,pb,right-pb]
    for pattern in range(1,16):add(mask(set().union(*(r for i,r in enumerate(regions) if pattern>>i&1))))
    # Data subsets and their same-side shadow ancillas have different boundaries.
    for p in rows:
        add(p.supp);add(p.supp|(p.supp<<n));add(base^p.supp)
    rng=random.Random(290926+N+len(hw['bridges']))
    for _ in range(96):
        add(base^mask(rng.sample(range(N),rng.choice([2,3,4]))))
    return sorted(seen),'module perturbations, four-region unions, supports, 96 seeded perturbations'

def matching_size(cut,edges):
    adj={}
    for u,v in edges:
        if ((cut>>u)^(cut>>v))&1:
            if not(cut>>u&1):u,v=v,u
            adj.setdefault(u,[]).append(v)
    matched={}
    def augment(u,seen):
        for v in adj[u]:
            if v in seen:continue
            seen.add(v)
            if v not in matched or augment(matched[v],seen):matched[v]=u;return True
        return False
    return sum(augment(u,set()) for u in adj)

def verify_certificate(cert,hw,n,rows):
    weights=[(mask(w['hardware_cut']),Fraction(w['weight'])) for w in cert['weights']]
    pot={int(q):Fraction(v) for q,v in cert['vertex_potentials'].items()}
    require(all(w>=0 for c,w in weights) and all(y>=0 for y in pot.values()),'negative certificate')
    denominator=sum(pot.values());require(denominator>0,'zero capacity')
    numerator=Fraction(0)
    for entry,(c,w) in zip(cert['weights'],weights):
        value=chi(rows,n,c&((1<<n)-1));require(value==entry['chi'],'cut demand mismatch');numerator+=w*value
    bad_double=False
    for u,v in hw['edges']:
        cost=sum(w for c,w in weights if ((c>>u)^(c>>v))&1)
        require(cost<=pot.get(u,0)+pot.get(v,0),'infeasible edge certificate')
        bad_double |= 2*cost>pot.get(u,0)+pot.get(v,0)
    require(bad_double,'doubled-weight negative control survived')
    require(str(numerator/denominator)==cert['ratio'],'incorrect rational ratio')
    return math.ceil(numerator/denominator)

def solve(hw,n,rows):
    import warnings
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    cuts,scope=candidate_cuts(hw,n,rows);edges=hw['edges'];N=hw['N'];nc=len(cuts);cache={}
    def demand(c):
        U=c&((1<<n)-1)
        if U not in cache:cache[U]=chi(rows,n,U)
        return cache[U]
    demands=[demand(c) for c in cuts];rr=[];cc=[];vv=[]
    for j,c in enumerate(cuts):
        if not demands[j]:continue
        for i,(u,v) in enumerate(edges):
            if ((c>>u)^(c>>v))&1:rr.append(i);cc.append(j);vv.append(1)
    for i,(u,v) in enumerate(edges):rr.extend([i,i]);cc.extend([nc+u,nc+v]);vv.extend([-1,-1])
    for q in range(N):rr.append(len(edges));cc.append(nc+q);vv.append(1)
    A=coo_matrix((vv,(rr,cc)),shape=(len(edges)+1,nc+N)).tocsr()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        lp=linprog([-d for d in demands]+[0]*N,A_ub=A,b_ub=[0]*len(edges)+[1],bounds=(0,None),method='highs',options={'threads':1,'time_limit':12})
    require(lp.success,'LP did not finish; no certificate claimed')
    weights={j:Fraction(float(v)).limit_denominator(100000) for j,v in enumerate(lp.x[:nc]) if v>1e-8}
    pots={q:Fraction(float(v)).limit_denominator(100000) for q,v in enumerate(lp.x[nc:]) if v>1e-8}
    shortage=Fraction(0)
    for u,v in edges:
        cost=sum(w for j,w in weights.items() if ((cuts[j]>>u)^(cuts[j]>>v))&1)
        shortage=max(shortage,cost-pots.get(u,0)-pots.get(v,0))
    if shortage:pots={q:pots.get(q,Fraction(0))+shortage/2 for q in range(N)}
    num=sum(w*demands[j] for j,w in weights.items());den=sum(pots.values());ratio=num/den
    best=Fraction(0);bestcut=None
    for c,d in zip(cuts,demands):
        if d:
            nu=matching_size(c,edges);require(nu>0,'disconnected positive demand')
            r=Fraction(d,nu)
            if r>best:best=r;bestcut=c
    result=dict(candidate_cuts=nc,scope=scope,ratio=str(ratio),integer_bound=math.ceil(ratio),
        weights=[dict(hardware_cut=list(bits(cuts[j])),chi=demands[j],weight=str(w)) for j,w in weights.items()],
        vertex_potentials={str(q):str(v) for q,v in pots.items()},rounding_repair=str(shortage),
        best_evaluated_single_cut_ratio=str(best),best_evaluated_single_cut=list(bits(bestcut)),
        all_hardware_cuts_evaluated=N<=14,LP_float_objective=-float(lp.fun),
        all_edges_exactly_verified=True,doubled_weights_rejected=True)
    verify_certificate(result,hw,n,rows)
    return result
