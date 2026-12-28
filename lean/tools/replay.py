#!/usr/bin/env python3
"""Rebuild the actual project, print theorem types, walk kernel dependencies and replay modules."""
from pathlib import Path
import argparse, concurrent.futures as cf, csv, hashlib, json, os, re, subprocess as sp, sys, tempfile
ROOT=Path(__file__).resolve().parents[1]
os.chdir(ROOT)
LOG=ROOT/'verification'
LOG.mkdir(exist_ok=True)
PYTHON=[sys.executable,'-B','-I']
def ensure(ok,why):
    if not ok: raise SystemExit('FAIL '+why)
def run(args,log,expect_ok=True):
    print('Running',log,flush=True)
    with (LOG/log).open('w') as out:
        proc=sp.run(args,stdout=out,stderr=sp.STDOUT)
    text=(LOG/log).read_text(errors='replace')
    if (proc.returncode==0)!=expect_ok:
        print(text[-2800:])
        raise SystemExit('Unexpected exit in verification/'+log)
    return text
def sources():
    files=[Path(d+'.lean') for d in ['C3','IntrinsicCost','Audit']]
    for d in ['C3','IntrinsicCost','Audit','upstream/Definitions']:
        files+=sorted(Path(d).rglob('*.lean'))
    return {str(f.with_suffix('')).removeprefix('upstream/').replace('/','.'):f for f in files}
def checkpins(pkg):
    lock=json.loads(Path('lake-manifest.json').read_text())
    opts={} if not pkg else {p['name']:Path(p['dir']) for p in json.loads(Path(pkg).read_text())['packages'] if p['type']=='path'}
    pins=[]
    for p in lock['packages']:
        name=p['name']
        root=opts.get(name,Path('.lake/packages')/name)
        def git(*args):
            return sp.check_output(['git','-C',str(root),*args],text=True).strip()
        ensure(git('rev-parse','HEAD')==p['rev'],name+' revision mismatch')
        ensure(not git('status','--short','--untracked-files=no'),name+' has modified tracked sources')
        pins.append(name+' '+p['rev'])
    (LOG/'revisions.txt').write_text('\n'.join(pins)+'\n')
    print('PASS',len(pins),'pinned dependencies',flush=True)
def names():
    result=Path('tools/baseline.txt').read_text().splitlines()
    with open('work/results.tsv') as f:
        rows=csv.DictReader(f,delimiter='\t')
        ensure(rows.fieldnames==['id','declaration'],'expected id and declaration in results.tsv')
        for row in rows:
            name=row['declaration']
            ensure(row['id'] and name and re.fullmatch(r'[\w.\']+',name),str(row))
            result.append(name)
    return list(dict.fromkeys(result))
def controls(tmp):
    for kind in ('DroppedDistance','SorryControl'):
        f=tmp/(kind+'.lean')
        f.write_bytes(Path('tools/controls/'+kind+'.lean.txt').read_bytes())
        t=run(['lean','-DautoImplicit=false',str(f)],kind+'.log',kind!='DroppedDistance')
        if kind=='DroppedDistance':
            ensure('assumption' in t and 'failed' in t and 'C.distance' in t,'wrong diagnostic for missing hypothesis')
        else:
            ensure('sorryAx' in t,'gap did not propagate')
            run(PYTHON+['scripts/axiom_gate.py',str(LOG/(kind+'.log'))],'reject-gap.log',False)
            t=run(PYTHON+['scripts/scan.py',str(f)],'reject-token.log',False)
            ensure('forbidden token sorry' in t,'scan failed for wrong reason')
    print('PASS missing distance and proof hole rejected',flush=True)
def audit(args):
    # Called by Lake so lean and leanchecker use the same imports and toolchain.
    os.environ['PATH']=sp.check_output(['lean','--print-prefix'],text=True).strip()+'/bin:'+os.environ['PATH']
    mods=sources()
    wanted=names()
    with tempfile.TemporaryDirectory(dir=LOG) as d:
        tmp=Path(d)
        f=tmp/'Declarations.lean'
        text=Path('tools/Closure.lean.txt').read_text()+'\n\n'
        text+=''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in wanted)
        f.write_text(text)
        t=run(['lean','-DautoImplicit=false',str(f)],'declarations.log')
        checked=set(re.findall(r'^CHECKED_MODULE (\S+)',t,re.M))
        ensure(checked==set(mods),'module set differs from C3 imports '+repr(checked^set(mods)))
        ensure('project modules' in t and 'axioms used:' in t,'missing closure report')
        print('PASS reached all',len(checked),'project modules from C3',flush=True)
        print(run(PYTHON+['scripts/axiom_gate.py',str(LOG/'declarations.log'),'--require',str(f)],'axioms.log').strip())
        if not args.quick:
            controls(tmp)
        if args.grouped:
            script=tmp/'ReplayProject.lean'
            script.write_bytes(Path('tools/ReplayProject.lean.txt').read_bytes())
            targets=tmp/'registered.txt'
            targets.write_text('\n'.join(wanted)+'\n')
            report=run(['lean','--run',str(script),'C3',str(len(mods)),str(targets)],'grouped.log')
            ensure(set(re.findall(r'^module (\S+)',report,re.M))==set(mods),'grouped module mismatch')
            summary=report.strip().splitlines()[-1]
            ensure(re.fullmatch(r'PASS [1-9][0-9]* project constants rebuilt, '+str(len(wanted))+
                                r' registrations checked',summary),'incomplete grouped replay')
            print(summary,flush=True)
            return
    if args.quick:
        print('QUICK mode skips negative controls and leanchecker')
        return
    # Replay each non-aggregator separately to limit memory. Modules with
    # children should be import-only. Do not use a bare prefix for the whole library.
    jobs=[]
    for m,f in mods.items():
        if any(x.startswith(m+'.') for x in mods):
            ensure(all(not line.strip() or line.startswith(('import ','--')) for line in f.read_text().splitlines()),'move proofs into a leaf module: '+m)
        else:jobs.append(m)
    def replay(m):
        r=sp.run(['leanchecker','--verbose',m],stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if r.returncode or 'replaying '+m not in r.stdout: return 'FAIL '+m+'\n'+r.stdout
        return 'PASS '+m
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool, (LOG/'kernel.log').open('w') as out:
        print('Replaying',len(jobs),'modules with leanchecker',flush=True)
        for i,msg in enumerate(pool.map(replay,jobs),1):
            print(msg,file=out,flush=True)
            ensure(msg.startswith('PASS'),msg)
            if i%10==0:print(i,'of',len(jobs),flush=True)
    print('PASS leanchecker',len(jobs),'leaf modules',flush=True)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages',help='optional Lake manifest with local paths for existing pinned checkouts')
    parser.add_argument('--jobs',type=int,default=2,help='parallel kernel processes')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--grouped',action='store_true',help='replay project constants together against a fresh Mathlib import')
    mode.add_argument('--quick',action='store_true',help='skip controls and kernel replay during development')
    parser.add_argument('--internal',action='store_true',help=argparse.SUPPRESS)
    args=parser.parse_args()
    if args.internal:
        audit(args)
        return
    os.environ.setdefault('LEAN_NUM_THREADS','4')
    stamp=LOG/'PASS.txt'
    stamp.unlink(missing_ok=True)
    for name in ['grouped.log','kernel.log','axioms.log','declarations.log','revisions.txt','DroppedDistance.log','SorryControl.log','reject-gap.log','reject-token.log']:
        (LOG/name).unlink(missing_ok=True)
    lake=['lake']+(['--packages='+str(Path(args.packages).resolve())] if args.packages else [])
    print(run(PYTHON+['scripts/link_upstream.py','--check'],'links.log').strip())
    print(run(PYTHON+['scripts/scan.py',*map(str,sources().values())],'scan.log').strip())
    ensure('4.33.1' in run(['lean','--version'],'version.log'),'wrong Lean version')
    run(lake+['build','C3'],'build.log')
    checkpins(args.packages)
    sp.run(lake+['env',*PYTHON,'tools/replay.py','--internal',*sys.argv[1:]],check=True)
    receipt=('QUICK' if args.quick else 'GROUPED' if args.grouped else 'FULL')+' CHECK PASSED\n'
    for p in sorted(list(sources().values())+[Path(n) for n in ('lake-manifest.json','lean-toolchain','lakefile.toml','work/results.tsv','tools/baseline.txt')]):
        receipt+=hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p)+'\n'
    stamp.write_text(receipt)
    print(receipt.splitlines()[0])
if __name__=='__main__':main()
