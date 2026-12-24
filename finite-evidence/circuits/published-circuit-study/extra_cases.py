"""Published saved schedule, literal matrix inputs, and an explicit sparse proxy lift."""
from lab import *
from tanner_cases import finish
import argparse,ast

def color(n):
    path=OUT/'sources/asc-color-codes.py';tree=ast.parse(path.read_text())
    fun=next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name.startswith(f'color_{n}_'))
    matrices={}
    for node in fun.body:
        if isinstance(node,ast.Assign) and isinstance(node.value,ast.Call):
            key=node.targets[0].id
            if key in ['H_x','H_z']:matrices[key]=ast.literal_eval(node.value.args[0])
    rows=css_rows(*[[[q for q,v in enumerate(row) if v] for row in matrices[k]] for k in ['H_x','H_z']])
    d=finish(f'color{n}',n,rows,dict(family='triangular color',source='ASC literal author matrices',
        source_sha256=sha(path),commit='bbb54a64994c4dc0a7115dea3d2dc3d362c178b8',
        schedule='source-schedule.json: alternating edge-coloring schedule with twelve CNOT layers, kept as a reproducible baseline; six-layer-schedule.json: six CNOT layers, constructed and verified independently by us in the interleaved scheduling model of Zhang et al., to whom the model and the six-layer result are due; they publish no schedule for this code',distance='source label only; not certified'))
    return d,alternating(d)

def saved_steane():
    path=OUT/'sources/asc-best-scheduling.json';src=json.loads(path.read_text())
    remap={**{q:q-6 for q in range(6,13)},**{q:q+7 for q in range(6)}}
    bands=[[('CX',remap[g['control']],remap[g['target']]) for g in l['gates']] for l in src['full_schedule']['layers']]
    hx=[[] for _ in range(3)];hz=[[] for _ in range(3)]
    for layer in bands:
        for _,a,b in layer:
            if a>=7:hx[a-7].append(b)
            else:hz[b-10].append(a)
    d=finish('steane7-asc',7,css_rows(hx,hz),dict(family='Steane',source='ASC example/best_scheduling.json',source_sha256=sha(path),
        commit='bbb54a64994c4dc0a7115dea3d2dc3d362c178b8',labeling='source ancillas 0..5, data 6..12; remapped with fixed data labels'))
    rows=[Pauli(*r) for r in d['rows']]
    return d,[[('RX' if p.x else 'R',a) for p,a in zip(rows,d['ancillas'])]]+bands+[[('MX' if p.x else 'M',a) for p,a in zip(rows,d['ancillas'])]]

def surface_native(n):
    root=OUT/'results'/f'surface{n}';d=json.loads((root/'definition.json').read_text());s=json.loads((root/'source-schedule.json').read_text())
    rows=[Pauli(*r) for r in d['rows']]
    d['name']+= '-native';d['metadata']['variant']='absorb explicit H into native RX/MX; same four CX layers'
    bands=[[g for g in l if g[0]=='CX'] for l in s];bands=[l for l in bands if l]
    return d,[[('RX' if p.x else 'R',a) for p,a in zip(rows,d['ancillas'])]]+bands+[[('MX' if p.x else 'M',a) for p,a in zip(rows,d['ancillas'])]]

def proxy():
    src=OUT/'results/bb72';d=json.loads((src/'definition.json').read_text());s=json.loads((src/'source-schedule.json').read_text())
    N=d['hardware']['N'];adj=[[] for _ in range(N)]
    for a,b in d['hardware']['edges']:adj[a].append(b);adj[b].append(a)
    port={};owner={};nextq=N
    for a,neighbors in enumerate(adj):
        for offset in range(0,len(neighbors),3):
            p=nextq;nextq+=1;owner[p]=a
            for b in sorted(neighbors)[offset:offset+3]:port[a,b]=p
    edges=[[a,p] for p,a in owner.items()]+[[port[a,b],port[b,a]] for a,b in d['hardware']['edges']]
    d['name']='bb72-proxy';d['hardware']=dict(N=nextq,edges=edges,kind='degree-four proxy incidence graph',coordinates=None)
    d['metadata']['proxy']='Two endpoint proxies per original vertex, groups of three incidences; five-CX clean-path recipe; no planarity or fault-tolerance claim'
    rows=[Pauli(*r) for r in d['rows']]
    steps=[[('RX' if p.x else 'R',a) for p,a in zip(rows,d['ancillas'])]+[('R',p) for p in owner]]
    calls=[]
    for layer in s:
        block=[[] for _ in range(5)]
        for name,*qs in layer:
            if name!='CX':continue
            a,b=qs;x,y=port[a,b],port[b,a]
            for t,g in enumerate([('CX',a,x),('CX',x,y),('CX',y,b),('CX',x,y),('CX',a,x)]):block[t].append(g)
            calls.append(dict(start_layer=len(steps),path=[a,x,y,b]))
        if any(block):steps+=block
    steps+=[[('MX' if p.x else 'M',a) for p,a in zip(rows,d['ancillas'])]]
    d['proxy_sites']=list(owner);d['proxy_calls']=calls
    return d,steps

def proxy_verify(d,steps):
    n=d['n'];N=d['hardware']['N'];r=len(d['rows']);rows=[Pauli(*x) for x in d['rows']]
    actual=stim.Circuit();events=[];prepared=set();touched=set()
    for layer in steps:
        for name,*qs in layer:
            if name in ['R','RX']:
                require(qs[0]>=n and qs[0] not in touched,'invalid initial reset');prepared.add(qs[0])
                if name=='RX':actual.append('H',qs)
            elif name in ['M','MX']:
                a=N+len(events);events.append((qs[0],name))
                actual.append('H',[a]);actual.append('CX' if name=='MX' else 'CZ',[a,*qs]);actual.append('H',[a])
            else:actual.append(name,qs)
            touched.update(qs)
    require(prepared==set(d['ancillas']+d['proxy_sites']),'proxy preparation not explicit')
    ideal=reference(rows,d['ancillas'],N+r)
    for i,(q,name) in enumerate(events):
        ideal.append('CX',[q,N+i])
        if name=='MX':ideal.append('H',[q])
    a=stim.TableauSimulator();a.set_num_qubits(N+r+n)
    for q in range(n):a.h(q);a.cnot(q,N+r+q)
    b=a.copy();a.do(actual);b.do(ideal)
    require(a.canonical_stabilizers()==b.canonical_stabilizers(),'full proxy Choi mismatch')
    for q in d['proxy_sites']:require(a.peek_z(q)==1,'proxy not returned clean')
    wrong=a.copy();wrong.x(0);require(wrong.canonical_stabilizers()!=b.canonical_stabilizers(),'wrong data control missed')
    # Tiny clean-path isometry and missing uncompute control, independently checked on Bell inputs.
    u=stim.TableauSimulator();u.set_num_qubits(6);u.h(0,3);u.cnot(0,4);u.cnot(3,5);v=u.copy()
    u.do(stim.Circuit('CX 0 1 1 2 2 3 1 2 0 1'));v.cnot(0,3)
    require(u.canonical_stabilizers()==v.canonical_stabilizers(),'clean path lemma')
    u.cnot(0,1);require(u.canonical_stabilizers()!=v.canonical_stabilizers(),'uncompute negative control')
    return dict(all_input_all_branch_Choi_isometry=True,proxies_return_exactly_zero=True,
        clean_path_isometry_verified=True,missing_uncompute_rejected=True,wrong_output_rejected=True)

def main():
    p=argparse.ArgumentParser();p.add_argument('case');args=p.parse_args();start=guard()
    if args.case.startswith('color'):d,s=color(int(args.case[5:]))
    elif args.case=='steane7-asc':d,s=saved_steane()
    elif args.case=='bb72-proxy':d,s=proxy()
    else:d,s=surface_native(int(args.case[7]))
    root=OUT/'results'/d['name'];root.mkdir(exist_ok=True)
    m=hardware_metrics(d,s);deg=max(Counter(q for e in d['hardware']['edges'] for q in e).values())
    if 'proxy_sites' in d:certificate=proxy_verify(d,s)
    else:require(not properness(d,s),'improper Tanner order');certificate=verify_instrument(d,s)
    write(root/'definition.json',d);write(root/'source-schedule.json',s)
    report=dict(status='pass',**m,certificate=certificate,hardware_max_degree=deg,
        restricted_Tanner_CX_lower=None if 'proxy_sites' in d else deg,
        restricted_Tanner_CX_optimal=False if 'proxy_sites' in d else m['CX_containing_depth']==deg,
        preparation_and_readout_included=True,definition_sha256=sha(root/'definition.json'),schedule_sha256=sha(root/'source-schedule.json'),
        script_sha256=sha(__file__),resources=resources(start))
    write(root/'verified.json',report);print(json.dumps(dict(case=d['name'],total=m['total_quantum_depth'],CX=m['CX_containing_depth'],N=d['hardware']['N'],degree=deg,resources=report['resources'])),flush=True)
if __name__=='__main__':main()
