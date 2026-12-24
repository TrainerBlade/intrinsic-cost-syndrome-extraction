"""Finite candidate search, followed by exact rational depth certificates."""
from lab import *
import argparse
from bounds import matching_size

def cuts_for(d):
    n=d['n'];hw=d['hardware'];N=hw['N'];full=(1<<N)-1;seen=set();adj=[set() for _ in range(N)]
    for u,v in hw['edges']:adj[u].add(v);adj[v].add(u)
    def add(qs):
        c=mask(qs);c=min(c,full^c)
        if c and c&((1<<n)-1) not in [0,(1<<n)-1]:seen.add(c)
    for q in range(n):add([q])
    anchors=list(range(N)) if N<65 else sorted(random.Random(12).sample(range(N),48))
    for q in anchors:
        add({q}|adj[q])
        if N<100:add({q}|adj[q]|set().union(*(adj[k] for k in adj[q])))
    for i in range(1,9):add(range(N*i//10));add(range(n*i//10))
    coords=hw.get('coordinates')
    if coords:
        for axis in range(len(coords[0])):
            vals=sorted(set(c[axis] for c in coords))
            for value in vals[:-1]:add(q for q,c in enumerate(coords) if c[axis]<=value)
    # For a seeded hardware cut, visit the remaining sites in index order.
    # Add a site only when strictly more than half its neighbors are already in U.
    rows=[Pauli(*r) for r in d['rows']]
    for p,a in list(zip(rows,d['ancillas']))[:24]:add([a,*bits(p.supp)])
    rng=random.Random(29811)
    for _ in range(24):
        U=set(rng.sample(range(n),rng.randrange(1,n)))
        for a in range(n,N):
            if len(adj[a]&U)*2>len(adj[a]):U.add(a)
        add(U)
    return sorted(seen)

def verify(cert,d):
    n=d['n'];N=d['hardware']['N'];rows=[Pauli(*r) for r in d['rows']];sy=[p.sym(n) for p in rows];rankS=dense_rank(sy,2*n)
    numerator=Fraction(0);weights=[]
    for w in cert['weights']:
        c=mask(w['hardware_cut']);U=c&((1<<n)-1);V=((1<<n)-1)^U
        value=dense_rank([s&(U|(U<<n)) for s in sy],2*n)+dense_rank([s&(V|(V<<n)) for s in sy],2*n)-rankS
        require(value==w['chi'],'independent dense cut rank disagreement');weight=Fraction(w['weight']);require(weight>=0,'negative cut weight')
        numerator+=weight*value;weights.append((c,weight))
    potentials={int(q):Fraction(v) for q,v in cert['potentials'].items()};require(all(v>=0 for v in potentials.values()),'negative potential')
    bad=False
    for u,v in d['hardware']['edges']:
        cost=sum(w for c,w in weights if ((c>>u)^(c>>v))&1);capacity=potentials.get(u,0)+potentials.get(v,0)
        require(cost<=capacity,'edge inequality failed');bad|=2*cost>capacity
    ratio=numerator/sum(potentials.values());require(str(ratio)==cert['rank2_ratio'] and bad,'rational ratio / negative control')
    single=cert['best_matching_cut'];c=mask(single['hardware_cut']);edges=d['hardware']['edges']
    b=sum(((c>>u)^(c>>v))&1 for u,v in edges);nu=matching_size(c,edges)
    require((b,nu)==(single['boundary_edges'],single['matching_capacity']),'cut capacity wrong')
    return dict(exact_rational_edge_inequalities=True,independent_dense_binary_ranks=True,doubled_weight_negative_control=True)

def main():
    parser=argparse.ArgumentParser();parser.add_argument('case');a=parser.parse_args();start=guard();root=OUT/'results'/a.case
    d=json.loads((root/'definition.json').read_text());rows=[Pauli(*r) for r in d['rows']];n=d['n'];N=d['hardware']['N'];edges=d['hardware']['edges']
    cuts=cuts_for(d);demands=[chi(rows,n,c&((1<<n)-1)) for c in cuts];nc=len(cuts)
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    rr=[];cc=[];vv=[]
    for j,c in enumerate(cuts):
        if not demands[j]:continue
        for i,(u,v) in enumerate(edges):
            if ((c>>u)^(c>>v))&1:rr.append(i);cc.append(j);vv.append(1)
    for i,(u,v) in enumerate(edges):rr.extend([i,i]);cc.extend([nc+u,nc+v]);vv.extend([-1,-1])
    for q in range(N):rr.append(len(edges));cc.append(nc+q);vv.append(1)
    A=coo_matrix((vv,(rr,cc)),shape=(len(edges)+1,nc+N)).tocsr()
    import warnings
    with warnings.catch_warnings():
        warnings.simplefilter('ignore');lp=linprog([-v for v in demands]+[0]*N,A_ub=A,b_ub=[0]*len(edges)+[1],bounds=(0,None),method='highs',options={'threads':1,'time_limit':10})
    require(lp.success,'bounded LP failed; no result admitted')
    weights={j:Fraction(float(v)).limit_denominator(100000) for j,v in enumerate(lp.x[:nc]) if v>1e-8}
    pots={q:Fraction(float(v)).limit_denominator(100000) for q,v in enumerate(lp.x[nc:]) if v>1e-8}
    shortage=max([Fraction(0)]+[sum(w for j,w in weights.items() if ((cuts[j]>>u)^(cuts[j]>>v))&1)-pots.get(u,0)-pots.get(v,0) for u,v in edges])
    if shortage:pots={q:pots.get(q,Fraction(0))+shortage/2 for q in range(N)}
    ratio=sum(w*demands[j] for j,w in weights.items())/sum(pots.values())
    best=None
    for c,value in zip(cuts,demands):
        if not value:continue
        nu=matching_size(c,edges);require(nu>0,'positive demand disconnected')
        b=sum(((c>>u)^(c>>v))&1 for u,v in edges)
        item=dict(hardware_cut=list(bits(c)),data_cut=list(bits(c&((1<<n)-1))),chi=value,boundary_edges=b,matching_capacity=nu,
            rank2_ratio=str(Fraction(value,nu)),general_edge_ratio=str(Fraction(value,2*b)))
        if best is None or Fraction(item['rank2_ratio'])>Fraction(best['rank2_ratio']):best=item
    cert=dict(rank2_ratio=str(ratio),rank2_integer=math.ceil(ratio),general_two_qubit_integer=math.ceil(ratio/2),
        weights=[dict(hardware_cut=list(bits(cuts[j])),chi=demands[j],weight=str(w)) for j,w in weights.items()],
        potentials={str(q):str(v) for q,v in pots.items()},candidate_count=nc,all_cuts_searched=False,
        candidate_scope='data singletons; sampled balls/support neighborhoods; index and coordinate sweeps; 24 seeded cuts extended in index order, adding a site only if strictly more than half its neighbors are inside (ties stay outside before canonicalization)',
        best_matching_cut=best,rounding_repair=str(shortage),definition_sha256=sha(root/'definition.json'),script_sha256=sha(__file__))
    cert['verification']=verify(cert,d);cert['resources']=resources(start)
    write(root/'cut-certificate.json',cert)
    print(json.dumps(dict(case=a.case,rank2_depth_lower=cert['rank2_integer'],general_depth_lower=cert['general_two_qubit_integer'],ratio=str(ratio),cuts=nc,resources=cert['resources'])),flush=True)

if __name__=='__main__':main()
