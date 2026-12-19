"""Cross-check the original inputs, kernel receipts and independent build."""
from pathlib import Path
import hashlib, json, re, os
os.chdir(Path(__file__).resolve().parents[1])
root=Path('evidence')
def read(name): return json.loads((root/name).read_text())
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def require(ok,what):
    if not ok: raise SystemExit('Missing or inconsistent evidence for '+what)
sources=read('source-scan.json')
for f,h in sources['hashes'].items():
    require(sha(Path(f))==h,f)
for f,r in read('frozen-source-check.json').items():
    require(sha(Path(f))==r['ported'],f)
checkers=['Lean paranoid','lean4lean','nanoda','con-leche','con-ron','Lean default']
def receipt(name,expected):
    result=(root/(name+'.log')).read_text()
    require(int((root/(name+'.exit')).read_text())==expected,name+' exit')
    if expected==0:
        require(re.findall(r'^(.+) kernel accepts the solution$',result,re.M)==checkers,name+' kernel list')
        require('kernel rejected' not in result,name+' rejections')
    return result
c=receipt('comparator',0)
require('Your solution is okay!' in c,'positive verdict')
for side in ['Challenge','Solution']:
    require('Building '+side in c,'build '+side)
    lines=[line for line in c.splitlines() if line.startswith('Exporting ') and line.endswith(' from '+side)]
    require(len(lines)==1 and re.findall(r'\bfrozen\w+',lines[0])==sources['frozen_names'],side+' all 15 exports')
n=receipt('negative',1)
require("theorem statement do not match: 'frozenForward'" in n,'negative control')
build=read('build.json')
require(build['projectModules']==337 and build['trust']==0 and build['manifest']==sha(Path('lake-manifest.json')),'build')
for name,r in build['modules'].items():
    require(r['source']==sources['hashes'][name.replace('.','/')+'.lean'],name)
audit=read('audit.json')
for m in ['Main','FrozenComponents','SemanticChecks','Signatures','Audit']:
    require(audit[m]['exit']==0 and audit[m]['log_sha256']==sha(root/(m+'.log')),m)
require(audit['axiom_audit']['BOFFA_AXIOMS']=='[propext, Classical.choice, Quot.sound]','audit axioms')
print('Verified the recorded combined comparator pass, negative control, build and axiom audit.')
if (root/'project-check.exit').is_file():
    p=receipt('project-check',0)
    require('Uses axioms:' in p,'default project axiom report')
    print('Verified the recorded default-project check.')
if (root/'all-boffa.exit').is_file():
    replay=receipt('all-boffa',0)
    require('Uses axioms:' in replay,'module check axiom report')
    inventory=read('coverage.json')
    require(inventory['missing']==0 and inventory['component_count']==336,'root coverage')
    entries=[json.loads(line) for line in (root/'module-roots.jsonl').read_text().splitlines()]
    selected={tuple(x['name']) for x in entries if x['kind']=='safe'}
    require(len(selected)==inventory['selected_unique']==11470,'module roots')
    require(inventory['axioms']==['Classical.choice','Quot.sound','propext'],'module audit')
    require(set((root/'modules.txt').read_text().splitlines())==set(build['modules']),'module identities')
    export=Path('AllBoffa.ndjson')
    if export.exists(): require(sha(export)==inventory['export_sha256'],'module export')
    print('Verified the separate recorded replay for all 11,470 distinct safe project names.')
extra=root/'full-imports'
if (extra/'project-check.exit').is_file():
    code=int((extra/'project-check.exit').read_text())
    log=(extra/'project-check.log').read_text()
    require(code==1 and 'nanoda exited with 137' in log and log.count('kernel accepts the solution')==5,'full import status')
    print('Separate full-import test did NOT pass. Five acceptances, NanoDa exit 137.')
