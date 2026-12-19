"""Run the original entrypoint, signatures, axiom and semantic interface checks."""
import hashlib, json, os, re, subprocess, sys
from pathlib import Path
os.chdir(Path(__file__).resolve().parents[1])
out=Path('evidence')
build=Path('.lake/rebuild')
manifest=json.loads((out/'build.json').read_text())
scan=json.loads((out/'source-scan.json').read_text())
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def check_inputs():
    for f,h in scan['hashes'].items():
        if digest(Path(f))!=h: sys.exit('Source changed: '+f)
    for name,rec in manifest['modules'].items():
        base=Path(name.replace('.','/'))
        if digest(base.with_suffix('.lean'))!=rec['source'] or digest((build/base).with_suffix('.olean'))!=rec['olean']:
            sys.exit('Source or object changed: '+name)
check_inputs()
deps=sorted(Path('.lake/packages').glob('*/.lake/build/lib/lean'))
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(d.resolve()) for d in [build]+deps))
report={}
for name in ['Main','FrozenComponents','SemanticChecks','Signatures','Audit']:
    cmd=['lean','--trust=0',name+'.lean']
    log=out/(name+'.log')
    with log.open('w') as fp:
        r=subprocess.run(cmd,env=env,stdout=fp,stderr=subprocess.STDOUT)
    s=log.read_text()
    report[name]={'command':cmd,'exit':r.returncode,'warnings':s.count('warning:'),'log_sha256':digest(log)}
    print(name,r.returncode,flush=True)
    if r.returncode or 'sorryAx' in s or re.search(r'declaration uses .sorry.',s):
        print(s[-1600:],flush=True)
        sys.exit(1)
    if name=='Audit':
        if 'AXIOM_AUDIT_PASS' not in s: sys.exit('Missing audit receipt')
        report['axiom_audit']=dict(re.findall(r'^(BOFFA_\w+)=(.*)$',s,re.M))
        print(report['axiom_audit'])
check_inputs()
(out/'audit.json').write_text(json.dumps(report,indent=2)+'\n')
