"""Read saved artifacts; separately check expansion, chronological branches and rational bounds."""
from lab import *
from cut_bounds import verify as verify_cut
from grid_bus import metrics as grid_metrics,certify_gadget,gadget
from extra_cases import proxy_verify
import argparse

def trajectory(g,seed):
    N=g['physical_sites'];d=g['terminal_count'];s=stim.TableauSimulator();s.set_num_qubits(N+d)
    for q in range(d):s.h(q);s.cnot(q,N+q)
    target=stim.TableauSimulator();target.set_num_qubits(2*d)
    for q in range(d):target.h(q);target.cnot(q,d+q)
    for q in range(1,d):target.cnot(q,0) if g['dual'] else target.cnot(0,q)
    records={};randoms=0
    for layer in g['steps']:
        for x in layer:
            name=x['op'];qs=x['qubits']
            if name=='R':s.reset(*qs)
            elif name=='RX':s.reset_x(*qs)
            elif name in ['M','MX','MXX','MZZ']:
                p=stim.PauliString(N+d)
                for q in qs:p[q]='X' if 'X' in name else 'Z'
                e=s.peek_observable_expectation(p)
                value=bool(seed>>randoms&1) if e==0 else e==-1
                randoms+=e==0;records[x['record']]=value;s.postselect_observable(p,desired_value=value)
            elif 'condition_xor' in x:
                if sum(records[r] for r in x['condition_xor'])%2:s.do(circuit([(name,*qs)],N+d))
            else:s.do(circuit([(name,*qs)],N+d))
    for p in target.canonical_stabilizers():
        obs=stim.PauliString(N+d);obs.sign=p.sign
        for q in range(d):obs[q]=p[q];obs[N+q]=p[d+q]
        require(s.peek_observable_expectation(obs)==1,'direct adaptive trajectory failed')
    return randoms,tuple(sorted(records.items()))

def direct_gadget(g,exhaustive=False):
    seen={};R=g['records'];seeds=range(1<<R) if exhaustive else [0,(1<<R)-1]+[random.Random(j+198).getrandbits(R) for j in range(6)]
    for seed in seeds:
        rand,key=trajectory(g,seed);seen[key]=Fraction(1,1<<rand)
    if exhaustive:require(sum(seen.values())==1,'gadget branch probabilities do not sum to one')
    return dict(distinct_CP_branches=len(seen),exhaustive=exhaustive,exact_normalization=exhaustive,
        chronological_MXX_MZZ_and_classical_XOR=True)

def grid_read(root,d):
    steps=json.loads((root/'physical-schedule.json').read_text());regs=json.loads((root/'gadgets.json').read_text());calls=json.loads((root/'gadget-calls.json').read_text())
    def key(x):return json.dumps(x,sort_keys=True)
    expected=[Counter() for _ in steps]
    for call in calls:
        g=regs[call['gadget_key']]['gadget'];require(len(set(call['physical_sites']))==g['physical_sites'],'noninjective gadget placement')
        for t,layer in enumerate(g['steps']):
            for op in layer:
                x=dict(op,qubits=[call['physical_sites'][q] for q in op['qubits']])
                if 'record' in x:x['record']+=call['record_offset']
                if 'condition_xor' in x:x['condition_xor']=[r+call['record_offset'] for r in x['condition_xor']]
                expected[call['start_layer']+t][key(x)]+=1
    leftover=[]
    for t,layer in enumerate(steps):
        saved=Counter(key(x) for x in layer)
        require(not expected[t]-saved,'expanded gadget differs from physical schedule')
        extra=[json.loads(x) for x,count in (saved-expected[t]).items() for _ in range(count)]
        require(all(x['op'] in ['R','RX','M','MX'] and x['qubits'][0] in d['ancillas'] for x in extra),'unexplained physical operations')
        if extra:leftover.append(sorted((x['op'],*x['qubits']) for x in extra))
    skeleton=json.loads((root/'skeleton.json').read_text())
    expected_readouts=[sorted(tuple(g) for g in l if g[0]!='CX') for l in skeleton];expected_readouts=[x for x in expected_readouts if x]
    require(leftover==expected_readouts,'physical syndrome operations differ from skeleton')
    records=[x['record'] for l in steps for x in l if 'record' in x]
    require(sorted(records)==list(range(len(records))),'records not distinct and consecutive')
    checks=[]
    for item in regs.values():certify_gadget(item['gadget']);checks.append(direct_gadget(item['gadget']))
    c=verify_instrument(d,skeleton,direct_count=3);m=grid_metrics(d,steps)
    return dict(metrics=m,exact_expansion=True,gadgets=checks,skeleton_Choi=c['all_input_all_branch_Choi_isometry'])

def main():
    p=argparse.ArgumentParser();p.add_argument('case');a=p.parse_args();start=guard()
    if a.case=='tiny-adaptive':
        checks=[]
        for size in [2,3]:
            for dual in [False,True]:
                g=gadget(size,0,list(range(1,size)),dual);certify_gadget(g);checks.append(direct_gadget(g,True))
        write(OUT/'results/tiny-adaptive-readback.json',dict(status='pass',checks=checks,resources=resources(start)));return
    root=OUT/'results'/a.case;d=json.loads((root/'definition.json').read_text());report=json.loads((root/'verified.json').read_text())
    validate_definition(d);require(sha(root/'definition.json')==report['definition_sha256'],'definition changed')
    if a.case.endswith('-grid'):
        require(sha(root/'physical-schedule.json')==report['schedule_sha256'],'physical schedule changed');check=grid_read(root,d)
    else:
        require(sha(root/'source-schedule.json')==report['schedule_sha256'],'schedule changed');s=json.loads((root/'source-schedule.json').read_text())
        check=dict(metrics=hardware_metrics(d,s),instrument=proxy_verify(d,s) if 'proxy_sites' in d else verify_instrument(d,s,direct_count=3))
        if 'alternating' in report:
            ap=root/'alternating-schedule.json';require(sha(ap)==report['alternating']['schedule_sha256'],'alternating schedule changed')
            alt=json.loads(ap.read_text());check['alternating']=dict(metrics=hardware_metrics(d,alt),instrument=verify_instrument(d,alt,direct_count=2))
        for prefix in ['matching','oriented','six-layer']:
            path=root/(prefix+'-schedule.json')
            if path.exists():
                vr=json.loads((root/(prefix+'-verified.json')).read_text());require(sha(path)==vr['schedule_sha256'],'variant schedule changed')
                s=json.loads(path.read_text());require(not properness(d,s),'variant improper');check[prefix]=dict(metrics=hardware_metrics(d,s),instrument=verify_instrument(d,s,direct_count=3))
    for k in ['total_quantum_depth','CX_containing_depth','two_qubit_depth','gate_counts']:require(check['metrics'][k]==report[k],f'reported metric differs: {k}')
    cert=json.loads((root/'cut-certificate.json').read_text());require(cert['definition_sha256']==sha(root/'definition.json'),'certificate input mismatch');check['cut']=verify_cut(cert,d)
    out=dict(status='pass',case=a.case,checks=check,script_sha256=sha(__file__),resources=resources(start));write(root/'readback.json',out)
    print(json.dumps(dict(case=a.case,status='pass',resources=out['resources'])),flush=True)
if __name__=='__main__':main()
