"""DBT Fig.12 / Algorithm 3 with all physical measurements and corrections."""
from lab import *
from tanner_cases import hgp
import argparse

def gadget(length,control_port,target_ports,dual=False):
    """Eight physical layers, including five-layer cat preparation."""
    d=1+len(target_ports);bus=list(range(d,d+length));steps=[[] for _ in range(8)];record=0
    def op(t,name,qs,condition=None):
        nonlocal record
        x=dict(op=name,qubits=list(qs))
        if condition is not None:x['condition_xor']=condition
        if name in ['M','MX','MXX','MZZ']:x['record']=record;record+=1
        steps[t].append(x);return x.get('record')
    for a in bus:op(0,'R' if dual else 'RX',[a])
    for j in range(0,length-1,2):
        r=op(1,'MXX' if dual else 'MZZ',[bus[j],bus[j+1]])
        op(2,'Z' if dual else 'X',[bus[j+1]],[r])
    odd=[]
    for j in range(1,length-1,2):odd.append((j,op(3,'MXX' if dual else 'MZZ',[bus[j],bus[j+1]])))
    for j,a in enumerate(bus):
        cond=[r for edge,r in odd if edge<j]
        if cond:op(4,'Z' if dual else 'X',[a],cond)
    anchor=bus[control_port];op(5,'CX',[anchor,0] if dual else [0,anchor])
    for j,port in enumerate(target_ports):op(5,'CX',[j+1,bus[port]] if dual else [bus[port],j+1])
    anchor_record=op(6,'MX' if dual else 'M',[anchor]);others=[]
    for a in bus:
        if a!=anchor:others.append(op(6,'M' if dual else 'MX',[a]))
    op(7,'X' if dual else 'Z',[0],others)
    for j in range(len(target_ports)):op(7,'Z' if dual else 'X',[j+1],[anchor_record])
    return dict(length=length,control_port=control_port,target_ports=target_ports,dual=dual,
        terminal_count=d,physical_sites=d+length,records=record,steps=steps)

def certify_gadget(g):
    """Exact Stinespring certificate: the terminal/reference output is the pure ideal Choi state."""
    N=g['physical_sites'];d=g['terminal_count'];R=g['records'];total=N+R+d
    sim=stim.TableauSimulator();sim.set_num_qubits(total)
    for q in range(d):sim.h(q);sim.cnot(q,N+R+q)
    program=stim.Circuit();seen=set()
    for layer in g['steps']:
        for op in layer:
            name=op['op'];qs=op['qubits']
            if name in ['R','RX']:
                require(not set(qs)&seen,'gadget reset was not initial')
                if name=='RX':program.append('H',qs)
            elif name in ['M','MX','MXX','MZZ']:
                a=N+op['record'];program.append('H',[a]);axis='X' if 'X' in name else 'Z'
                for q in qs:program.append('C'+axis,[a,q])
                program.append('H',[a])
            elif 'condition_xor' in op:
                for r in op['condition_xor']:program.append('C'+name,[N+r,*qs])
            else:program.append(name,qs)
            seen.update(qs)
    sim.do(program)
    target=stim.TableauSimulator();target.set_num_qubits(2*d)
    for q in range(d):target.h(q);target.cnot(q,d+q)
    for q in range(1,d):target.cnot(q,0) if g['dual'] else target.cnot(0,q)
    observables=[]
    for p in target.canonical_stabilizers():
        mapped=stim.PauliString(total);mapped.sign=p.sign
        for q in range(d):mapped[q]=p[q];mapped[N+R+q]=p[d+q]
        require(sim.peek_observable_expectation(mapped)==1,'gadget Choi channel failure');observables.append(mapped)
    # Omit the final physical feedforward layer in a negative-control channel.
    broken=stim.TableauSimulator();broken.set_num_qubits(total)
    for q in range(d):broken.h(q);broken.cnot(q,N+R+q)
    truncated=program.copy()
    corrections=sum(len(x.get('condition_xor',[])) for x in g['steps'][7])
    # Stim can merge adjacent gates, so reconstruct without the final layer instead.
    end=stim.Circuit()
    for x in g['steps'][7]:
        for r in x.get('condition_xor',[]):end.append('C'+x['op'],[N+r,*x['qubits']])
    broken.do(program);broken.do(end.inverse())
    require(any(broken.peek_observable_expectation(p)!=1 for p in observables),'feedforward negative control not rejected')
    return dict(exact_all_input_unitary_channel=True,pure_terminal_reference_Choi_generators=2*d,
        discarded_environment_independent_of_input=True,all_CP_branches_by_pure_Choi_and_CPTP=True,
        missing_final_feedforward_rejected=True,verification_record_qubits_not_physical_resources=True)

def metrics(d,steps):
    edges={frozenset(e) for e in d['hardware']['edges']};used_records=set();names=Counter();two=set();cx=set();conditionals=0
    for t,layer in enumerate(steps):
        used=set();produced=[]
        for x in layer:
            qs=x['qubits'];require(not set(qs)&used,'grid layer collision');used.update(qs)
            require(all(0<=q<d['hardware']['N'] for q in qs),'grid site outside budget')
            if len(qs)==2:require(frozenset(qs) in edges,'nonlocal grid operation');two.add(t)
            if x['op']=='CX':cx.add(t)
            if 'condition_xor' in x:require(set(x['condition_xor'])<=used_records,'future classical control');conditionals+=1
            if 'record' in x:require(x['record'] not in used_records,'repeated record');produced.append(x['record'])
            names[x['op']]+=1
        used_records.update(produced)
    return dict(total_quantum_depth=len(steps),CX_containing_depth=len(cx),two_qubit_depth=len(two),gate_counts=dict(names),
        conditional_quantum_operations=conditionals,classical_measurement_records=len(used_records),all_edges_and_layers_verified=True)

def main():
    p=argparse.ArgumentParser();p.add_argument('length',type=int,choices=[6,7]);a=p.parse_args();start=guard()
    d,_=hgp(a.length);name=d['name']+'-grid';d['name']=name;root=OUT/'results'/name;root.mkdir(exist_ok=True)
    # Integer-coordinate main vertices, half-integer bridge lattice. Source Fig.11.
    coords=[x[:2] for x in d['hardware']['coordinates']];mainN=len(coords);width=a.length+3
    lookup={tuple(x):j for j,x in enumerate(coords)}
    bus={(i,j):mainN+i*width+j for i in range(width) for j in range(width)}
    bcoords=[[2*i+1,2*j+1] for i in range(width) for j in range(width)]
    edges=[]
    for i in range(width):
        for j in range(width):
            edges.append([lookup[2*i,2*j],bus[i,j]])
            if i+1<width:edges.append([bus[i,j],bus[i+1,j]])
            if j+1<width:edges.append([bus[i,j],bus[i,j+1]])
    d['hardware']=dict(N=2*width*width,edges=edges,kind='DBT local two-sublattice grid with horizontal/vertical cat buses',coordinates=coords+bcoords,
        locality='coordinates scaled by 2; main-bus distance sqrt(2); bus-bus distance 2; no long-range physical edges')
    d['metadata'].update(source='2109.14599v1 Proposition 6, Fig.11-12, Algorithm 3',primitive_model='CX,MXX,MZZ and local preparation, measurement, conditional Pauli; all duration 1',
        interface='same labeled data sites; bridge qubits discarded/reset and each readout measured once')
    rows=[Pauli(*p) for p in d['rows']];steps=[];skeleton=[];registry={};calls=[];record=0;syndrome=[]
    def add_readout(xrows,prep):
        nonlocal record
        layer=[];simple=[]
        for idx in xrows:
            name=('RX' if rows[idx].x else 'R') if prep else ('MX' if rows[idx].x else 'M');site=d['ancillas'][idx]
            x=dict(op=name,qubits=[site]);simple.append((name,site))
            if not prep:x['record']=record;syndrome.append(dict(record=record,row=idx));record+=1
            layer.append(x)
        steps.append(layer);skeleton.append(simple)
    for isx in [True,False]:
        selected=[j for j,p in enumerate(rows) if bool(p.x)==isx];add_readout(selected,True)
        for orientation in ['horizontal','vertical']:
            varying=0 if orientation=='horizontal' else 1
            groups=sorted({coords[d['ancillas'][j]][varying] for j in selected})
            for value in groups:
                block=[[] for _ in range(8)];abstract=[]
                for idx in selected:
                    site=d['ancillas'][idx];x,y=coords[site];i,j=x//2,y//2
                    if coords[site][varying]!=value:continue
                    targets=[q for q in bits(rows[idx].supp) if coords[q][1-varying]==coords[site][1-varying]]
                    if not targets:continue
                    ports=[coords[q][varying]//2 for q in targets];control=(i if varying==0 else j)
                    key=json.dumps([width,control,ports,not isx]);g=gadget(width,control,ports,not isx)
                    if key not in registry:registry[key]=dict(gadget=g,certificate=certify_gadget(g))
                    buses=[bus[k,j] for k in range(width)] if varying==0 else [bus[i,k] for k in range(width)]
                    physical=[site,*targets,*buses];offset=record
                    for t,layer in enumerate(g['steps']):
                        for op in layer:
                            z=dict(op,qubits=[physical[q] for q in op['qubits']])
                            if 'record' in z:z['record']+=offset
                            if 'condition_xor' in z:z['condition_xor']=[r+offset for r in z['condition_xor']]
                            block[t].append(z)
                    calls.append(dict(start_layer=len(steps),gadget_key=key,physical_sites=physical,record_offset=offset));record+=g['records']
                    abstract.append([('CX',site,q) if isx else ('CX',q,site) for q in targets])
                steps.extend(block)
                for t in range(max(map(len,abstract))):skeleton.append([g[t] for g in abstract if t<len(g)])
        add_readout(selected,False)
    d['syndrome_records']=syndrome
    certificate=verify_instrument(d,skeleton,direct_count=3)
    m=metrics(d,steps);expected=16*(a.length+3)+4;require(m['total_quantum_depth']==expected,'published depth formula mismatch')
    write(root/'definition.json',d);write(root/'physical-schedule.json',steps);write(root/'skeleton.json',skeleton);write(root/'gadgets.json',registry);write(root/'gadget-calls.json',calls)
    report=dict(status='pass',**m,certificate=dict(compositional_all_input_all_branch_CP_proof=True,gadget_unitary_channels=len(registry),
        skeleton_instrument=certificate,composition='each reset cat-bus gadget is the exact multi-CNOT channel on arbitrary terminal/reference inputs; compose with certified syndrome skeleton'),
        preparation_and_readout_included=True,feedforward_applied_as_counted_quantum_operations=True,
        source_formula=expected,ancilla_count=d['hardware']['N']-d['n'],definition_sha256=sha(root/'definition.json'),
        schedule_sha256=sha(root/'physical-schedule.json'),script_sha256=sha(__file__),resources=resources(start))
    write(root/'verified.json',report);print(json.dumps(dict(case=name,depth=expected,ancillas=report['ancilla_count'],gadgets=len(registry),resources=report['resources'])),flush=True)

if __name__=='__main__':main()
