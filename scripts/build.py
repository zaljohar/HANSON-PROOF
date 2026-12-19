"""Independent clean build. Only third-party libraries use their existing objects."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse, hashlib, json, os, re, subprocess, time
os.chdir(Path(__file__).resolve().parents[1])
ap=argparse.ArgumentParser()
ap.add_argument('-j',type=int,default=3)
ap.add_argument('--resume',action='store_true')
args=ap.parse_args()
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
v=subprocess.check_output(['lean','--version'],text=True).strip()
assert 'version 4.36.0,' in v,v
b=Path('.lake/rebuild')
b.mkdir(exist_ok=True,parents=True)
out=Path('evidence')
out.mkdir(exist_ok=True)
paths=[str(p.resolve()) for p in Path(os.environ.get('BOFFA_PACKAGES','.lake/packages')).glob('*/.lake/build/lib/lean')]
assert paths,'Run lake exe cache get'
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(b.resolve())]+paths))
idx=b/'receipts.json'
old=json.loads(idx.read_text()) if args.resume and idx.exists() else {}
files={'.'.join(p.with_suffix('').parts):p for p in Path('Boffa').glob('*.lean')}
files['Boffa']=Path('Boffa.lean')
deps={m:set(re.findall(r'^\s*import\s+(Boffa[\w.]+)',p.read_text(),re.M)) for m,p in files.items()}
sha={m:digest(p) for m,p in files.items()}
def compile_one(m,key):
    p=files[m]
    o=(b/p).with_suffix('.olean')
    o.parent.mkdir(exist_ok=True,parents=True)
    rec=old.get(m)
    if rec and rec['key']==key and o.is_file() and digest(o)==rec['olean']: return rec
    cmd=['lean','--trust=0','-o',str(o),str(p)]
    r=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (b/(m+'.log')).write_text(r.stdout)
    if r.returncode or re.search(r'declaration uses .sorry.',r.stdout): raise RuntimeError(m+'\n'+r.stdout[:2000])
    if m=='Boffa': (out/'aggregate.log').write_text(r.stdout)
    return dict(source=sha[m],key=key,olean=digest(o),warnings=r.stdout.count('warning:'))
start=time.monotonic()
done,pending,futures={},set(files),{}
with ThreadPoolExecutor(args.j) as pool:
    while pending or futures:
        todo=sorted(m for m in pending if deps[m]<=done.keys())
        for m in todo[:args.j-len(futures)]:
            pending.remove(m)
            key=hashlib.sha256((v+digest(Path('lake-manifest.json'))+sha[m]+''.join(done[k]['key'] for k in sorted(deps[m]))).encode()).hexdigest()
            futures[pool.submit(compile_one,m,key)]=m
        assert futures,pending
        for f in wait(futures,return_when=FIRST_COMPLETED)[0]:
            m=futures.pop(f)
            done[m]=f.result()
            idx.write_text(json.dumps({**old,**done},sort_keys=True))
            if len(done)%20==0 or m=='Boffa': print(len(done),m,round(time.monotonic()-start,1),flush=True)
assert all(sha[m]==digest(p) for m,p in files.items())
summary=dict(lean=v,trust=0,projectModules=len(done),warnings=sum(r['warnings'] for r in done.values()),manifest=digest(Path('lake-manifest.json')),modules=done)
(out/'build.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')
print('Verified',len(done),'modules. Warnings',summary['warnings'])
