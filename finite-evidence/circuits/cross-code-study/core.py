"""Signed stabilizers and a guarded native-Stim laboratory; no QLX import."""
import os
for _key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS',
             'VECLIB_MAXIMUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[_key]='1'
import sys
sys.dont_write_bytecode=True
from pathlib import Path
ROOT=Path(__file__).resolve().parent
LAB=ROOT.parent
REPO=LAB.parents[1]
sys.path.insert(0,str(LAB/'native-deps'))
import ast, ctypes, hashlib, importlib.util, itertools, json, math, random
import resource, signal, time
from dataclasses import dataclass
import stim

def require(ok,msg):
    if not ok: raise AssertionError(msg)

def thermal():
    ctypes.CDLL('/System/Library/Frameworks/Foundation.framework/Foundation')
    lib=ctypes.CDLL('/usr/lib/libobjc.A.dylib')
    lib.objc_getClass.argtypes=[ctypes.c_char_p];lib.objc_getClass.restype=ctypes.c_void_p
    lib.sel_registerName.argtypes=[ctypes.c_char_p];lib.sel_registerName.restype=ctypes.c_void_p
    msg=ctypes.CFUNCTYPE(ctypes.c_void_p,ctypes.c_void_p,ctypes.c_void_p)(('objc_msgSend',lib))
    info=msg(lib.objc_getClass(b'NSProcessInfo'),lib.sel_registerName(b'processInfo'))
    state=ctypes.CFUNCTYPE(ctypes.c_long,ctypes.c_void_p,ctypes.c_void_p)(('objc_msgSend',lib))(info,lib.sel_registerName(b'thermalState'))
    require(state in (0,1),f'Thermal stop: {state}')
    return ['nominal','fair'][state]

def guard():
    os.nice(10);resource.setrlimit(resource.RLIMIT_CPU,(25,30));signal.alarm(40)
    return time.monotonic(),time.process_time(),thermal()

def resources(start):
    return dict(wall_seconds=time.monotonic()-start[0],cpu_seconds=time.process_time()-start[1],
        peak_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20,
        thermal_before=start[2],thermal_after=thermal(),numerical_threads=1,gpu=False,
        CPU_limit=[25,30],wall_alarm=40,nice_increment=10)

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def write(path,data):Path(path).write_text(json.dumps(data,indent=2)+'\n')
def bits(v):
    while v:
        b=v&-v;yield b.bit_length()-1;v^=b
def mask(qs):return sum(1<<q for q in qs)

def rank(rows):
    piv={}
    for v in rows:
        while v:
            k=v.bit_length()-1
            if k not in piv:piv[k]=v;break
            v^=piv[k]
    return len(piv)

def independent_indices(rows):
    chosen=[];vs=[]
    for i,v in enumerate(rows):
        if rank(vs+[v])>len(vs):chosen.append(i);vs.append(v)
    return chosen

def expression(v,rows):
    piv={}
    for i,w in enumerate(rows):
        c=1<<i
        while w:
            k=w.bit_length()-1
            if k not in piv:piv[k]=(w,c);break
            ww,cc=piv[k];w^=ww;c^=cc
    c=0
    while v:
        k=v.bit_length()-1
        require(k in piv,'row outside span')
        w,d=piv[k];v^=w;c^=d
    return c

# P(x,z,p)=i**p X**x Z**z. Canonical Hermitian letters contribute i per Y.
@dataclass(frozen=True)
class Pauli:
    x:int
    z:int
    p:int=0
    def __mul__(self,b):return Pauli(self.x^b.x,self.z^b.z,(self.p+b.p+2*(self.z&b.x).bit_count())%4)
    def sym(self,n):return self.x|(self.z<<n)
    @property
    def supp(self):return self.x|self.z
    @property
    def sign(self):
        d=(self.p-(self.x&self.z).bit_count())%4
        require(d in (0,2),'non-Hermitian Pauli')
        return d//2
    def letter(self,q):return 'IXZY'[((self.x>>q)&1)+2*((self.z>>q)&1)]
    def text(self,n):return ('-' if self.sign else '+')+''.join(self.letter(q) for q in range(n))
    def stim(self,n):return stim.PauliString(self.text(n))
    def data(self):return [self.x,self.z,self.p]

def product(rows,coeff):
    a=Pauli(0,0)
    for j in bits(coeff):a=a*rows[j]
    return a

def signed_map(original,basis,n):
    out=[]
    for row in original:
        c=expression(row.sym(n),[r.sym(n) for r in basis]);b=product(basis,c)
        require((row.x,row.z)==(b.x,b.z),'bad reconstruction')
        out.append(dict(xor=list(bits(c)),offset=(row.sign^b.sign)))
    return out

def chi(rows,n,U):
    full=(1<<n)-1;u=U|(U<<n);v=(full^U)|((full^U)<<n)
    sy=[r.sym(n) for r in rows]
    return rank([a&u for a in sy])+rank([a&v for a in sy])-rank(sy)

def dense_rank(rows,width):
    # Independent elimination, columns low-to-high, explicit 0/1 lists.
    a=[[(r>>j)&1 for j in range(width)] for r in rows];p=0
    for j in range(width):
        t=next((t for t in range(p,len(a)) if a[t][j]),None)
        if t is None:continue
        a[p],a[t]=a[t],a[p]
        for t in range(p+1,len(a)):
            if a[t][j]:a[t]=[x^y for x,y in zip(a[t],a[p])]
        p+=1
    return p

def kernel_rows(rows,n,outside):
    # Signed full-row combinations in the kernel of outside restriction.
    piv={};out=[];om=outside|(outside<<n)
    for row in rows:
        a=row;v=a.sym(n)&om
        while v:
            k=v.bit_length()-1
            if k not in piv:piv[k]=(v,a);break
            vv,b=piv[k];v^=vv;a=a*b
        if not v and a.supp:out.append(a)
    return out

def basis(rows,n,U,seed=0):
    local=[r for r in rows if not(r.supp&U) or r.supp&U==r.supp]
    kernels=kernel_rows(rows,n,((1<<n)-1)^U)+kernel_rows(rows,n,U)
    shared=[r for r in rows if r not in local]
    if seed:random.Random(seed).shuffle(shared)
    else:shared.sort(key=lambda r:(min((r.supp&U).bit_count(),(r.supp&~U).bit_count()),r.supp.bit_count()))
    candidates=local+sorted(kernels,key=lambda r:r.supp.bit_count())+shared
    chosen=[candidates[i] for i in independent_indices([r.sym(n) for r in candidates])]
    require(sum(bool(r.supp&U) and bool(r.supp&~U) for r in chosen)==chi(rows,n,U),'not cut adapted')
    signed_map(rows,chosen,n)
    return chosen

def schedule(gates,N,available=None):
    available=[0]*N if available is None else available.copy();timed=[]
    for g in gates:
        t=max(available[q] for q in g[1:])
        for q in g[1:]:available[q]=t+1
        timed.append((t,g))
    return timed,available

def inverse(gates):
    return [(dict(S='S_DAG',S_DAG='S').get(g[0],g[0]),*g[1:]) for g in reversed(gates)]
def swap(a,b):return [('CX',a,b),('CX',b,a),('CX',a,b)]
def circuit(gates,N):
    c=stim.Circuit();c.append('I',[N-1])
    for g in gates:c.append(g[0],g[1:])
    return c

def reference(rows,anc,N):
    # Native controlled Y/Z deliberately differs from compiler's CX synthesis.
    gates=[('H',a) for a in anc]
    for p,a in zip(rows,anc):
        for q in bits(p.supp):gates.append(('C'+p.letter(q),a,q))
        if p.sign:gates.append(('Z',a))
    gates += [('H',a) for a in anc]
    return circuit(gates,N)

def restore_layers(tokens):
    seen=set();layers=[[],[]]
    for start in range(len(tokens)):
        if start in seen or tokens[start]==start:continue
        cycle=[];q=start
        while q not in seen:seen.add(q);cycle.append(q);q=tokens[q]
        require(q==start,'not a permutation')
        for phase,offset in enumerate([0,1]):
            for i in range(len(cycle)):
                j=(offset-i)%len(cycle)
                if i<j:layers[phase].append((cycle[i],cycle[j]))
    return layers

def graph(n,U,c):
    # One shadow ancilla n+q at the same module as each data site q.
    left=set(bits(U))|{n+q for q in bits(U)};right=set(range(2*n))-left
    bridges=list(zip(sorted(left)[:c],sorted(right)[:c]));require(len(bridges)==c,'ports')
    edges=list(itertools.combinations(sorted(left),2))+list(itertools.combinations(sorted(right),2))+bridges
    return dict(N=2*n,left=sorted(left),bridges=[list(e) for e in bridges],edges=[list(e) for e in edges])

def records(rows,n,U,layout='preferred'):
    pools={True:[n+q for q in bits(U)],False:[n+q for q in bits(((1<<n)-1)^U)]}
    out=[None]*len(rows)
    # Local rows first; shared rows use less remote support where possible.
    order=sorted(range(len(rows)),key=lambda j:bool(rows[j].supp&U) and bool(rows[j].supp&~U))
    for j in order:
        r=rows[j];ls=(r.supp&U).bit_count();rs=(r.supp&~U).bit_count()
        side=True if not rs else False if not ls else (ls>=rs if layout=='preferred' else len(pools[True])>=len(pools[False]))
        if not pools[side]:
            require(ls and rs,'insufficient local record ancillas');side=not side
        prefer=n+j
        a=prefer if prefer in pools[side] else pools[side][0]
        pools[side].remove(a);out[j]=a
    return out

def compression(supp,root,x,tree=False):
    active=[root]+[q for q in supp if q!=root];gates=[]
    if not tree:return [('CX',root,q) if x else ('CX',q,root) for q in active[1:]]
    # Children before parents: comp^{-1} X_root comp (or Z_root) is the product.
    while len(active)>1:
        nxt=[]
        for j in range(0,len(active),2):
            a=active[j];nxt.append(a)
            if j+1<len(active):gates.append(('CX',a,active[j+1]) if x else ('CX',active[j+1],a))
        active=nxt
    return gates

def transaction(row,anc,position,a,b,left,mode,tree=False):
    ap=position[anc];own=ap in left;is_z=row.x==0
    support=[position[q] for q in bits(row.supp)]
    pre=[]
    if row.x and row.z:
        for q in bits(row.supp):
            if row.letter(q)=='Z':pre.append(('H',position[q]))
            elif row.letter(q)=='Y':pre.append(('S_DAG',position[q]))
    local=[q for q in support if (q in left)==own];remote=[q for q in support if (q in left)!=own]
    exp=pre+[('CX',q,ap) if is_z else ('CX',ap,q) for q in local]
    swaps=[]
    if remote:
        near,far=(a,b) if own else (b,a)
        root=far if far in remote else remote[0]
        comp=compression(remote,root,not is_z,tree)
        exp+=comp
        if root!=far:swaps.append((root,far))
        if ap!=near:swaps.append((ap,near))
        for u,v in swaps:exp+=swap(u,v)
        exp.append(('CX',far,near) if is_z else ('CX',near,far))
        if mode=='fixed':
            for u,v in reversed(swaps):exp+=swap(u,v)
            exp+=inverse(comp)+inverse(pre);swaps=[]
        else:
            perm={q:r for u,v in swaps for q,r in [(u,v),(v,u)]}
            exp += [(g[0],*(perm.get(q,q) for q in g[1:])) for g in inverse(comp)+inverse(pre)]
    else:exp+=inverse(pre)
    return exp,swaps

def compile_checks(rows,anc,hw,mode='retained',greedy=True,tree=False):
    N=hw['N'];left=set(hw['left']);tokens=list(range(N));pos=list(range(N))
    timed,available=schedule([('H',a) for r,a in zip(rows,anc) if r.x],N)
    def update(u,v):
        lu,lv=tokens[u],tokens[v];tokens[u],tokens[v]=lv,lu;pos[lu],pos[lv]=v,u
    pending=list(range(len(rows)));order=[]
    while pending:
        shortlist=sorted(pending,key=lambda j:(max(available[pos[q]] for q in [anc[j],*bits(rows[j].supp)]),j))[:16] if greedy else pending[:1]
        best=None
        for j in shortlist:
            seen=set()
            for a,b in hw['bridges']:
                exp,swaps=transaction(rows[j],anc[j],pos,a,b,left,mode,tree)
                if tuple(exp) in seen:continue
                seen.add(tuple(exp));new,end=schedule(exp,N,available)
                key=(max(t for t,g in new),sum(end),len(exp),j,a)
                if best is None or key<best[0]:best=(key,j,new,end,swaps)
        _,j,new,available,swaps=best
        for u,v in swaps:update(u,v)
        timed+=new;pending.remove(j);order.append(j)
    signs=[('Z' if r.x else 'X',pos[a]) for r,a in zip(rows,anc) if r.sign]
    final=signs+[('H',pos[a]) for r,a in zip(rows,anc) if r.x]
    new,available=schedule(final,N,available);timed+=new
    for layer in restore_layers(tokens):
        for u,v in layer:
            require((u in left)==(v in left),'nonlocal restore')
            new,available=schedule(swap(u,v),N,available);timed+=new;update(u,v)
    require(tokens==list(range(N)),'interface not restored')
    return sorted(timed,key=lambda tg:tg[0]),order

def direct_retained(rows,anc,hw):
    # Baseline: original check factors, without parity compression.
    N=hw['N'];tokens=list(range(N));pos=list(range(N));left=set(hw['left'])
    logical=[]
    for r,a in zip(rows,anc):
        if r.x:logical.append(('H',a))
        for q in bits(r.supp):
            if not r.x:logical.append(('CX',q,a));continue
            letter=r.letter(q)
            pre=[('H',q)] if letter=='Z' else [('S_DAG',q)] if letter=='Y' else []
            logical+=pre+[('CX',a,q)]+inverse(pre)
        if r.sign:logical.append(('Z' if r.x else 'X',a))
        if r.x:logical.append(('H',a))
    available=[0]*N;timed=[]
    def update(u,v):
        lu,lv=tokens[u],tokens[v];tokens[u],tokens[v]=lv,lu;pos[lu],pos[lv]=v,u
    for g in logical:
        name=g[0];qs=[pos[q] for q in g[1:]]
        if name!='CX' or ((qs[0] in left)==(qs[1] in left)):
            new,available=schedule([(name,*qs)],N,available)
        else:
            best=None
            for a,b in hw['bridges']:
                if qs[0] not in left:a,b=b,a
                swaps=[(u,v) for u,v in [(qs[0],a),(qs[1],b)] if u!=v]
                exp=[gg for u,v in swaps for gg in swap(u,v)]+[('CX',a,b)]
                new,end=schedule(exp,N,available);key=(max(end),sum(end),len(exp),a)
                if best is None or key<best[0]:best=(key,new,end,swaps)
            _,new,available,swaps=best
            for u,v in swaps:update(u,v)
        timed+=new
    for layer in restore_layers(tokens):
        for u,v in layer:
            require((u in left)==(v in left),'nonlocal restore')
            new,available=schedule(swap(u,v),N,available);timed+=new;update(u,v)
    require(tokens==list(range(N)),'interface')
    return sorted(timed,key=lambda tg:tg[0]),list(range(len(rows)))

def validate(timed,rows,anc,hw,path):
    N=hw['N'];left=set(hw['left']);edges={tuple(sorted(e)) for e in hw['edges']};used=set()
    for t,g in timed:
        require(g[0] in ('CX','H','S','S_DAG','X','Z'),'gate alphabet')
        require(len(set(g[1:]))==len(g)-1,'repeated operand')
        for q in g[1:]:
            require(0<=q<N and (t,q) not in used,'layer overlap');used.add((t,q))
        if g[0]=='CX':require(tuple(sorted(g[1:])) in edges,'forbidden edge')
    gates=[g for t,g in timed];target=reference(rows,anc,N).to_tableau()
    require(circuit(gates,N).to_tableau()==target,'full Clifford unitary mismatch')
    cross=[i for i,g in enumerate(gates) if g[0]=='CX' and ((g[1] in left)!=(g[2] in left))]
    if cross:
        i=cross[0];require(circuit(gates[:i]+gates[i+1:],N).to_tableau()!=target,'deleted CX did not fail')
    c=stim.Circuit();c.append('I',[N-1]);prev=0
    for t,g in timed:
        while prev<t:c.append('TICK');prev+=1
        c.append(g[0],g[1:])
    path.write_text(str(c)+'\n')
    weights=[r.supp.bit_count() for r in rows]
    return dict(circuit=path.name,circuit_sha256=sha(path),cx_layers=len({t for t,g in timed if g[0]=='CX'}),
        coherent_depth=max(t for t,g in timed)+1,crossing_cx=len(cross),total_cx=sum(g[0]=='CX' for g in gates),
        single_qubit_gates=sum(g[0]!='CX' for g in gates),total_gates=len(gates),max_weight=max(weights),
        total_support=sum(weights),max_incidence=max(sum(bool(r.supp>>q&1) for r in rows) for q in range(N)),
        full_unitary_certificate=True,deleted_crossing_cx_rejected=bool(cross))
