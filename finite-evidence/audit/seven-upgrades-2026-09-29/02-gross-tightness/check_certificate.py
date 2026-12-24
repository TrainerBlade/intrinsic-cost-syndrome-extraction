#!/usr/bin/env python3
"""Read-only independent certificate checker; Python standard library only.
Does not import verify_gross.py or NumPy. Parses the pinned uint8 .npy files.
"""
import ast
import hashlib
import json
from pathlib import Path
import struct

HERE=Path(__file__).resolve().parent
DATA=HERE.parents[2]/'numerics/data'
C=json.loads((HERE/'certificate.json').read_text())

def npy_rows(path):
    raw=path.read_bytes()
    assert raw[:6]==b'\x93NUMPY'
    major=raw[6]
    offset=10 if major==1 else 12
    n=struct.unpack('<H' if major==1 else '<I',raw[8:offset])[0]
    header=ast.literal_eval(raw[offset:offset+n].decode('latin1').strip())
    assert header['descr'] in ['|u1','<u1'] and not header['fortran_order']
    assert header['shape']==(72,144)
    data=raw[offset+n:]
    assert len(data)==72*144 and set(data)<={0,1}
    return [sum(data[144*r+j]<<j for j in range(144)) for r in range(72)]

def rank(rows):
    a=list(rows)
    result=0
    # Low bit pivots, triangular elimination on unprocessed rows.
    for c in range(max((x.bit_length() for x in a),default=0)):
        pivot=next((i for i in range(result,len(a)) if a[i]&(1<<c)),None)
        if pivot is None: continue
        a[result],a[pivot]=a[pivot],a[result]
        for i in range(result+1,len(a)):
            if a[i]&(1<<c): a[i]^=a[result]
        result+=1
    return result

def xorall(values):
    ans=0
    for v in values: ans^=v
    return ans

maskU=sum(1<<q for q in C['cut']['U'])
maskV=((1<<144)-1)^maskU
allrows={}
for s,info in C['sectors'].items():
    path=DATA/f'gross-H{s.lower()}.npy'
    assert hashlib.sha256(path.read_bytes()).hexdigest()==C['matrix_sha256'][s]
    rows=npy_rows(path); allrows[s]=rows
    selected=[rows[r] for r in info['selected_rows']]
    assert len(selected)==66 and rank(selected)==66
    cert=info['basis_rank_certificate']
    assert len(cert)==66 and len({v['pivot_column'] for v in cert})==66
    for entry in cert:
        x=int(entry['echelon_row_hex'],16)
        a=int(entry['basis_coefficients_hex'],16)
        assert x.bit_length()-1==entry['pivot_column']
        assert x==xorall(r for j,r in enumerate(selected) if a&(1<<j))
    for i,coeff in enumerate(info['all_row_recovery_coefficients_in_selected_order']):
        assert rows[i]==xorall(selected[j] for j in coeff)
    assert all(r.bit_count()==6 for r in rows)
    assert rank(rows)==66 and rank([r&maskU for r in rows])==48 and rank([r&maskV for r in rows])==48
    assert info['local_U']==[i for i,r in enumerate(rows) if not r&maskV]
    assert info['local_V']==[i for i,r in enumerate(rows) if not r&maskU]
    assert rank([rows[i] for i in info['local_U']])==18
    assert rank([rows[i] for i in info['local_V']])==18
    assert len(info['selected_crossing'])==30
    scheduled=[]
    for layer in C['schedule'][s]['controlled_pauli_layers']:
        assert len({e[0] for e in layer})==len(layer)
        assert len({e[1] for e in layer})==len(layer)
        for ctrl,q in layer:
            label,side=ctrl.split(':'); r=int(label[1:])
            assert label[0]==s
            assert side==('U' if maskU&(1<<q) else 'V')
            scheduled.append((r,q))
    expect={(r,q) for r in info['selected_rows'] for q in range(144) if rows[r]&(1<<q)}
    assert len(scheduled)==len(set(scheduled))==396 and set(scheduled)==expect

assert all((x&z).bit_count()%2==0 for x in allrows['X'] for z in allrows['Z'])
S=allrows['X']+[r<<144 for r in allrows['Z']]
L=[]
for name,mask in [('U',maskU),('V',maskV)]:
    lb=[int(x,16)|(int(z,16)<<144) for x,z in C['logical'][name]['quotient_basis_x_z_hex']]
    assert len(lb)==12 and rank(S+lb)-rank(S)==12
    for r in lb:
        x=r&((1<<144)-1); z=r>>144
        assert not (x|z)&~mask
        assert all(((x&(s>>144)).bit_count()+(z&(s&((1<<144)-1))).bit_count())%2==0 for s in S)
    assert all((((r&((1<<144)-1))&(s>>144)).bit_count()+((r>>144)&(s&((1<<144)-1))).bit_count())%2==0 for r in lb for s in lb)
    L+=lb
assert rank(S+L)-rank(S)==12
w=C['distinct_saved_balanced_witness']['qubits']
wm=sum(1<<i for i in w); wc=((1<<144)-1)^wm
assert len(w)==72 and wm!=maskU
assert sum(rank([r&wm for r in rows])+rank([r&wc for r in rows])-rank(rows) for rows in allrows.values())==56
for entry in C['fixed_port_depth_certificates']:
    nu=entry['nu']; t=(60+nu-1)//nu
    assert entry['native_SWAP_total_depth_upper']==2*t+16
    assert entry['CNOT_decomposed_SWAP_total_depth_upper']==4*t+18
    assert entry['fixed_port_rank_lower_arbitrary_local_two_qubit_gates']==(90+nu-1)//nu
    for layer in entry.get('pair_preparation_layer_trace',[]):
        endpoints=[p for edge in layer for p in edge]
        assert len(endpoints)==len(set(endpoints))
print('PASS: independent standard-library check of pinned inputs, elimination/recovery certificates, logical quotients, schedules, depth counts and distinct chi=56 witness.')
