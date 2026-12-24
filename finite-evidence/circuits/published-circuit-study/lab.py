"""Guarded exact circuit algebra; earlier labs are imported read-only."""
import os,sys
sys.dont_write_bytecode=True
from pathlib import Path
OUT=Path(__file__).resolve().parent
OLD=OUT.parent/'cross-code-study'
sys.path.insert(0,str(OLD))
from core import *
OUT=Path(__file__).resolve().parent
from fractions import Fraction
from collections import Counter,deque

def edge_colors(edges):
    """Exact Delta edge-coloring of a bipartite multigraph by regular completion."""
    if not edges:return []
    left=sorted({a for a,b in edges});right=sorted({b for a,b in edges})
    li={v:i for i,v in enumerate(left)};ri={v:i for i,v in enumerate(right)}
    count=max(len(left),len(right));pairs={};dl=[0]*count;dr=[0]*count
    for j,(a,b) in enumerate(edges):
        u,v=li[a],ri[b];pairs.setdefault((u,v),[]).append(j);dl[u]+=1;dr[v]+=1
    D=max(dl+dr);i=j=0
    while i<count and j<count:
        x=min(D-dl[i],D-dr[j])
        if x:pairs.setdefault((i,j),[]).extend([-1]*x);dl[i]+=x;dr[j]+=x
        if dl[i]==D:i+=1
        if dr[j]==D:j+=1
    layers=[]
    for _ in range(D):
        adj={u:[v for (a,v),items in pairs.items() if a==u and items] for u in range(count)};match={}
        def augment(u,seen):
            for v in adj[u]:
                if v in seen:continue
                seen.add(v)
                if v not in match or augment(match[v],seen):match[v]=u;return True
            return False
        require(all(augment(u,set()) for u in range(count)),'regular matching missing')
        selected=[]
        for v,u in match.items():
            item=pairs[u,v].pop()
            if item>=0:selected.append(item)
        layers.append(sorted(selected))
    require(sorted(j for l in layers for j in l)==list(range(len(edges))),'edge coloring coverage')
    return layers

def css_rows(hx,hz):return [Pauli(mask(x),0) for x in hx]+[Pauli(0,mask(z)) for z in hz]

def validate_definition(d):
    n=d['n'];rows=[Pauli(*p) for p in d['rows']]
    require(all(((a.x&b.z).bit_count()+(a.z&b.x).bit_count())%2==0 for a,b in itertools.combinations(rows,2)),'noncommuting rows')
    r=rank([p.sym(n) for p in rows]);require(r==dense_rank([p.sym(n) for p in rows],2*n),'rank implementations disagree')
    inds=independent_indices([p.sym(n) for p in rows]);base=[rows[i] for i in inds]
    maps=signed_map(rows,base,n);require(all(x['offset']==0 for x in maps),'unexpected CSS phase relation')
    d.update(rank=r,k=n-r,independent_indices=inds,syndrome_map=maps)
    require(len(d['ancillas'])==len(rows),'record count')

def hardware_metrics(d,steps):
    edges={frozenset(e) for e in d['hardware']['edges']};N=d['hardware']['N'];counts=Counter();cx=set();two=set()
    for t,layer in enumerate(steps):
        used=set()
        for g in layer:
            name,*qs=g;require(not used.intersection(qs),'overlap in layer');used.update(qs)
            require(all(isinstance(q,int) and 0<=q<N for q in qs),'bad site')
            require(name in ['R','RX','M','MX','CX','H','X','Z','MZZ'],'bad primitive')
            if len(qs)==2:require(frozenset(qs) in edges,'forbidden edge');two.add(t)
            if name=='CX':cx.add(t)
            counts[name]+=1
    return dict(total_quantum_depth=len(steps),CX_containing_depth=len(cx),two_qubit_depth=len(two),gate_counts=dict(counts))

def verify_instrument(d,steps,direct_count=5):
    """All-input coherent Choi certificate for nonadaptive Tanner programs."""
    n=d['n'];N=d['hardware']['N'];rows=[Pauli(*r) for r in d['rows']];r=len(rows)
    actual=stim.Circuit();events=[];touched=set();prepared=set()
    for t,layer in enumerate(steps):
        for name,*qs in layer:
            if name in ['R','RX']:
                q=qs[0];require(q>=n and q not in touched,'reset after using physical site')
                prepared.add(q)
                if name=='RX':actual.append('H',[q])
            elif name in ['M','MX']:
                q=qs[0];a=N+len(events);events.append(dict(layer=t,site=q,basis='X' if name=='MX' else 'Z',row=d['ancillas'].index(q)))
                actual.append('H',[a]);actual.append('CX' if name=='MX' else 'CZ',[a,q]);actual.append('H',[a])
            else:actual.append(name,qs)
            touched.update(qs)
    require(prepared==set(d['ancillas']) and len(events)==r,'preparation/readout mismatch')
    ideal=reference(rows,d['ancillas'],N+r)
    for i,e in enumerate(events):
        ideal.append('CX',[e['site'],N+i])
        if e['basis']=='X':ideal.append('H',[e['site']])
    initial=stim.TableauSimulator();initial.set_num_qubits(N+r+n)
    for q in range(n):initial.h(q);initial.cnot(q,N+r+q)
    a=initial.copy();b=initial.copy();a.do(actual);b.do(ideal)
    require(a.canonical_stabilizers()==b.canonical_stabilizers(),'all-input Choi isometry failure')
    neg=a.copy();p=next(x for x in rows if x.supp);q=next(bits(p.supp));neg.do(stim.Circuit(('Z' if p.x>>q&1 else 'X')+' '+str(q)))
    require(neg.canonical_stabilizers()!=b.canonical_stabilizers(),'wrong-output control failed to reject')
    # Independent chronological measurement check; exact probabilities on Choi input.
    inds=d['independent_indices'];base=[rows[j] for j in inds];rankS=len(base)
    patterns=list(range(1<<rankS)) if n<=7 else [0]+[random.Random(29531+j).getrandbits(rankS) for j in range(direct_count-1)]
    tested=0
    for pat in patterns:
        vals=[((sum((pat>>j&1) for j in m['xor'])%2)^m['offset']) for m in d['syndrome_map']]
        x=stim.TableauSimulator();x.set_num_qubits(N+n)
        for q in range(n):x.h(q);x.cnot(q,N+q)
        y=x.copy();randoms=0
        for layer in steps:
            for name,*qs in layer:
                if name=='R':x.reset(*qs)
                elif name=='RX':x.reset_x(*qs)
                elif name in ['M','MX']:
                    idx=d['ancillas'].index(qs[0]);obs=stim.PauliString(N+n);obs[qs[0]]='X' if name=='MX' else 'Z'
                    expectation=x.peek_observable_expectation(obs);require(expectation in [0,(-1)**vals[idx]],'inconsistent redundant branch')
                    randoms+=expectation==0;x.postselect_observable(obs,desired_value=bool(vals[idx]))
                else:x.do(circuit([(name,*qs)],N+n))
        for j,p in enumerate(base):y.postselect_observable(p.stim(N+n),desired_value=bool(pat>>j&1))
        for e in events:
            if vals[e['row']]:y.x(e['site'])
            if e['basis']=='X':y.h(e['site'])
        require(randoms==rankS,'branch normalization')
        require(x.canonical_stabilizers()==y.canonical_stabilizers(),'direct physical CP branch failed')
        tested+=1
    return dict(all_input_all_branch_Choi_isometry=True,direct_physical_branches=tested,
        branch_probability=f'2^-{rankS}',exhaustive=n<=7,wrong_output_rejected=True,
        redundant_syndromes='all listed records tied to a signed independent basis',
        physical_data_locations_fixed=True,events=events)

def alternating(d):
    rows=[Pauli(*r) for r in d['rows']];anc=d['ancillas'];steps=[[(('RX' if p.x else 'R'),a) for p,a in zip(rows,anc)]]
    for isx in [True,False]:
        pairs=[(a,q) for p,a in zip(rows,anc) if bool(p.x)==isx for q in bits(p.supp)]
        for color in edge_colors(pairs):steps.append([('CX',*(pairs[e] if isx else pairs[e][::-1])) for e in color])
    steps.append([(('MX' if p.x else 'M'),a) for p,a in zip(rows,anc)])
    return steps

def properness(d,steps):
    rows=[Pauli(*r) for r in d['rows']];times={}
    for t,layer in enumerate(steps):
        for name,*qs in layer:
            if name=='CX':
                a=next(q for q in qs if q>=d['n']);q=next(q for q in qs if q<d['n']);key=(d['ancillas'].index(a),q)
                require(key not in times,'repeated Tanner edge');times[key]=t
    require(len(times)==sum(p.supp.bit_count() for p in rows),'missing incidence gate')
    violations=[]
    for j,x in enumerate(rows):
        if not x.x:continue
        for k,z in enumerate(rows):
            if not z.z:continue
            if sum(times[j,q]<times[k,q] for q in bits(x.x&z.z))%2:violations.append([j,k])
    return violations
