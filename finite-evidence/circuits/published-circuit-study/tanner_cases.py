"""Primary-source circuits and independently implemented constructive recipes."""
from lab import *
import argparse

def finish(name,n,rows,meta,coords=None):
    anc=list(range(n,n+len(rows)));edges=[[a,q] for a,p in zip(anc,rows) for q in bits(p.supp)]
    d=dict(name=name,n=n,rows=[p.data() for p in rows],ancillas=anc,metadata=meta,
        hardware=dict(N=n+len(rows),edges=edges,kind='Tanner incidence',coordinates=coords))
    validate_definition(d)
    return d

def lifted(name,A,B,ell,meta):
    na,ma,nb,mb=len(A),len(A[0]),len(B),len(B[0]);n=(ma*nb+na*mb)*ell
    vv=lambda j,k,g:(j*nb+k)*ell+g%ell
    cc=lambda i,l,g:(ma*nb+i*mb+l)*ell+g%ell
    xid=lambda i,k,g:(i*nb+k)*ell+g%ell
    zid=lambda j,l,g:na*nb*ell+(j*mb+l)*ell+g%ell
    hx=[[] for _ in range(na*nb*ell)];hz=[[] for _ in range(ma*mb*ell)]
    Ae=[(i,j,h) for i,row in enumerate(A) for j,terms in enumerate(row) for h in terms]
    Be=[(k,l,h) for k,row in enumerate(B) for l,terms in enumerate(row) for h in terms]
    AA=edge_colors([(i,j) for i,j,h in Ae]);BB=edge_colors([(k,l) for k,l,h in Be])
    grouped={'A':[],'B':[]}
    for label,es,colors in [('A',Ae,AA),('B',Be,BB)]:
        for ids in colors:
            xp=[];zp=[]
            for idx in ids:
                a,b,h=es[idx]
                for g in range(ell):
                    if label=='A':
                        for k in range(nb):xp.append((xid(a,k,g),vv(b,k,g+h)))
                        for l in range(mb):zp.append((zid(b,l,g),cc(a,l,g-h)))
                    else:
                        for i in range(na):xp.append((xid(i,a,g),cc(i,b,g+h)))
                        for j in range(ma):zp.append((zid(j,b,g),vv(j,a,g-h)))
            grouped[label].append([xp,zp])
            for j,q in xp:hx[j].append(q)
            for j,q in zp:hz[j-len(hx)].append(q)
    require(all(len(x)==len(set(x)) for x in hx+hz),'cancelled multiedges not supported')
    meta.update(A=A,B=B,group=f'Z/{ell}',component_degrees=[len(AA),len(BB)],source_recipe='2608.19917v1 Eqs. (8)-(13); Macro-Scheduler Theorem 1')
    coords=[]
    for j in range(ma):
        for k in range(nb):
            for g in range(ell):coords.append([2*j,2*k,g])
    for i in range(na):
        for l in range(mb):
            for g in range(ell):coords.append([2*ma+2*i,2*nb+2*l,g])
    for i in range(na):
        for k in range(nb):
            for g in range(ell):coords.append([2*ma+2*i,2*k,g])
    for j in range(ma):
        for l in range(mb):
            for g in range(ell):coords.append([2*j,2*nb+2*l,g])
    d=finish(name,n,css_rows(hx,hz),meta,coords)
    # Merge whichever component gives the shallower balanced sandwich.
    a,b=min([('A','B'),('B','A')],key=lambda ab:len(grouped[ab[0]])+2*math.ceil(len(grouped[ab[1]])/2))
    middle=grouped[a];outer=grouped[b];q=math.ceil(len(outer)/2);bands=[[] for _ in range(2*q+len(middle))]
    def place(t,pairs,isx):
        bands[t]+=[('CX',n+j,data) if isx else ('CX',data,n+j) for j,data in pairs]
    for color,(xp,zp) in enumerate(outer):
        if color<q:place(color,xp,True);place(q+len(middle)+color,zp,False)
        else:place(color-q,zp,False);place(q+len(middle)+color-q,xp,True)
    for color,(xp,zp) in enumerate(middle):place(q+color,xp,True);place(q+color,zp,False)
    rows=[Pauli(*r) for r in d['rows']]
    steps=[[('RX' if p.x else 'R',a) for p,a in zip(rows,d['ancillas'])]]+bands+[[('MX' if p.x else 'M',a) for p,a in zip(rows,d['ancillas'])]]
    return d,steps

def hgp(v):
    H=[[(j+1)>>i&1 for j in range(v)] for i in range(3)]
    A=[[[0] if x else [] for x in row] for row in H]
    B=[[[0] if H[i][j] else [] for i in range(3)] for j in range(v)]
    return lifted('hgp'+str(v*v+9),A,B,1,dict(family='hypergraph product',construction='explicit saved seed; no asymptotic family claim'))

def bb(n):
    old=json.loads((OUT.parent/'primitive-family-study/families.json').read_text())['codes'][f'bb{n}']
    rows=[Pauli(*r) for r in old['rows']];d=finish(f'bb{n}',n,rows,dict(family='bivariate bicycle',source='2308.07915v2 Table 5 / Eq. (9)',prior_definition_sha256=sha(OUT.parent/'primitive-family-study/families.json')))
    ell,m=old['metadata']['l'],old['metadata']['m'];s=n//2
    def perm(i,h):return (i%ell+h[0])%ell+ell*((i//ell+h[1])%m)
    A=old['metadata']['a'];B=old['metadata']['b']
    # Source uses 1-based monomial labels; a transpose support is permutation inverse.
    XL=lambda h:[('CX',n+i,perm(i,h)) for i in range(s)]
    XR=lambda h:[('CX',n+i,s+perm(i,h)) for i in range(s)]
    LZ=lambda h:[('CX',perm(i,[-h[0],-h[1]]),n+s+i) for i in range(s)]
    RZ=lambda h:[('CX',s+perm(i,[-h[0],-h[1]]),n+s+i) for i in range(s)]
    steps=[[('R',n+s+i) for i in range(s)],
        [('RX',n+i) for i in range(s)]+RZ(A[0]),
        XL(A[1])+RZ(A[2]),XR(B[1])+LZ(B[0]),XR(B[0])+LZ(B[1]),XR(B[2])+LZ(B[2]),
        XL(A[0])+RZ(A[1]),XL(A[2])+[('M',n+s+i) for i in range(s)],
        [('MX',n+i) for i in range(s)]]
    return d,steps

def quantum_tanner(n):
    stem='633x212/{}_60_2_8.mtx' if n==60 else '633x633/{}_C2C2_144_12_11.mtx'
    matrices=[];source_hashes={}
    for label in ['HX','HZ']:
        path=OUT/'sources/qt-source'/stem.format(label);source_hashes[str(path.relative_to(OUT))]=sha(path)
        lines=[line for line in path.read_text().splitlines() if not line.startswith('%')];r,columns,nnz=map(int,lines[0].split());require(columns==n,'source length')
        mat=[[] for _ in range(r)]
        for line in lines[1:]:
            i,j,value=map(int,line.split());require(value==1,'nonbinary source');mat[i-1].append(j-1)
        require(sum(map(len,mat))==nnz,'source entry count');matrices.append(mat)
    d=finish(f'qt{n}',n,css_rows(*matrices),dict(family='quantum Tanner',source='2512.20532v1 Table 1 and original ancillary matrices',matrix_hashes=source_hashes,
        distance='filename distance is a source-reported estimate, not certified here'))
    require(d['k']==(2 if n==60 else 12),'published QT dimension mismatch')
    return d,alternating(d)

def surface(dsize):
    raw=stim.Circuit.generated('surface_code:rotated_memory_x',distance=dsize,rounds=1)
    instructions=list(raw);coordinates={};measure=set()
    for ins in instructions:
        if ins.name=='QUBIT_COORDS':coordinates[ins.targets_copy()[0].value]=list(ins.gate_args_copy())
        if ins.name=='MR':measure.update(t.value for t in ins.targets_copy())
    data=sorted(set(coordinates)-measure);anc=sorted(measure);mapping={q:i for i,q in enumerate(data+anc)};n=len(data)
    support={q:[] for q in anc};xanc=set();layers=[];layer=[];started=False
    for ins in instructions:
        name=ins.name;qs=[t.value for t in ins.targets_copy()]
        if name=='TICK':
            if layer:layers.append(layer);layer=[]
        elif name in ['R','RX']:
            layer.extend((name,mapping[q]) for q in qs if q in measure)
        elif name=='H':
            layer.extend(('H',mapping[q]) for q in qs)
        elif name=='CX':
            for a,b in zip(qs[::2],qs[1::2]):
                aq=a if a in measure else b;dq=b if a in measure else a
                support[aq].append(mapping[dq])
                if a in measure:xanc.add(a)
                layer.append(('CX',mapping[a],mapping[b]))
        elif name=='MR':
            layer.extend(('M',mapping[q]) for q in qs);layers.append(layer);break
    rows=[Pauli(mask(support[q]),0) if q in xanc else Pauli(0,mask(support[q])) for q in anc]
    dd=finish(f'surface{dsize}',n,rows,dict(family='surface control',source='Stim 1.16.0 noiseless first rotated-memory cycle; initial/final data measurements removed',source_circuit=str(raw)),[coordinates[q] for q in data+anc])
    dd['hardware']['kind']='local rotated square grid'
    return dd,layers

def main():
    p=argparse.ArgumentParser();p.add_argument('case');a=p.parse_args();start=guard()
    if a.case.startswith('bb'):d,steps=bb(int(a.case[2:]))
    elif a.case.startswith('hgp'):d,steps=hgp({45:6,58:7}[int(a.case[3:])])
    elif a.case=='lp40':d,steps=lifted('lp40',[[[0],[1]],[[2],[0]]],[[[0],[2]],[[1],[0]]],5,dict(family='nontrivial lifted product',construction='explicit 2x2 monomial protographs over Z/5; finite recipe instance'))
    elif a.case.startswith('qt'):d,steps=quantum_tanner(int(a.case[2:]))
    elif a.case.startswith('surface'):d,steps=surface(int(a.case[7:]))
    else:raise ValueError(a.case)
    root=OUT/'results'/a.case;root.mkdir(exist_ok=True)
    write(root/'definition.json',d)
    write(root/'source-schedule.json',steps)
    violations=properness(d,steps);require(not violations,'source schedule is improper')
    cert=verify_instrument(d,steps);metrics=hardware_metrics(d,steps)
    degree=max(Counter(q for e in d['hardware']['edges'] for q in e).values())
    report=dict(status='pass',**metrics,certificate=cert,restricted_fixed_incidence_CX_lower=degree,
        restricted_optimum_established=metrics['CX_containing_depth']==degree,
        optimality_scope='each listed Tanner edge used once, one ancilla per listed check; not arbitrary instrument synthesis',
        definition_sha256=sha(root/'definition.json'),schedule_sha256=sha(root/'source-schedule.json'),
        script_sha256=sha(__file__),lab_sha256=sha(OUT/'lab.py'),resources=resources(start))
    # A separated X/Z schedule on the identical graph gives a verified comparator.
    if not a.case.startswith('surface'):
        baseline=alternating(d);bc=verify_instrument(d,baseline,direct_count=2);bm=hardware_metrics(d,baseline)
        write(root/'alternating-schedule.json',baseline)
        report['alternating']=dict(**bm,certificate=bc,schedule_sha256=sha(root/'alternating-schedule.json'))
    report['resources']=resources(start);write(root/'verified.json',report)
    print(json.dumps(dict(case=a.case,n=d['n'],k=d['k'],CX_depth=metrics['CX_containing_depth'],total_depth=metrics['total_quantum_depth'],restricted_CX_lower=degree,resources=report['resources'])),flush=True)

if __name__=='__main__':main()
