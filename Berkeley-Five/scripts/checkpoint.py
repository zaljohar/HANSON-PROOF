"""Create a source checkpoint including the local dependency sources."""
from pathlib import Path
import hashlib,json,zipfile,datetime,sys
root=Path(__file__).resolve().parents[1]
checks=root/'verification/current'
assert json.loads((checks/'checks.json').read_text())['native_checks']=='pass'
v=checks/'independent'
for file in ('paranoid.exit','nanoda-strict.exit','frozen/comparator.exit'):
    if (v/file).read_text().strip()!='0':
        raise SystemExit(f'Unsuccessful check in {file}')
for file in ('paranoid.log','frozen/comparator.log'):
    log=(v/file).read_text()
    for name in ('Lean paranoid','lean4lean','nanoda','con-leche','con-ron','Lean default'):
        if f'{name} kernel accepts the solution' not in log.splitlines():
            raise SystemExit(f'No acceptance by {name} in {file}')
    for name in ('con-ron','con-leche'):
        if not any(line.startswith(name+': accepted ') and '(--verified)' in line for line in log.splitlines()):
            raise SystemExit(f'Missing verified result in {file}')
if not (v/'inventory.log').read_text().endswith('EXPORT_INVENTORY_PASS\n'):
    raise SystemExit('Missing endpoint inventory')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
hashes=json.loads((checks/'source-sha256.json').read_text())
assert {str(p.relative_to(root)) for p in (root/'Boffa').glob('*.lean')} == {name for name in hashes if name.startswith('Boffa/')}
for name,h in hashes.items():
    assert digest(root/name)==h,name
out=Path(sys.argv[1]) if len(sys.argv)>1 else root.parent
out.mkdir(parents=True,exist_ok=True)
stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
path=out/f'Berkeley-Five_{stamp}.zip'
files=[p for p in root.iterdir() if p.is_file() and p.suffix in {'.lean','.toml','.json','.md'}]+[root/'lean-toolchain',root/'.gitignore']
for s in ['Boffa','scripts','reference','verification/current','.lake/packages']:
    for p in (root/s).rglob('*'):
        if p.name in ("endpoints.ndjson", "endpoints.ndjson.zst") or not p.is_file() or p.suffix in ('.olean','.ilean','.pyc'):continue
        if '.git' in p.relative_to(root/s).parts:continue
        if '.lake' in p.relative_to(root/s).parts and 'proofwidgets/.lake/build/js/' not in str(p):continue
        if s=='Boffa' and p.suffix!='.lean':continue
        files.append(p)
with zipfile.ZipFile(path,'x',zipfile.ZIP_DEFLATED,compresslevel=5) as z:
    for p in sorted(files): z.write(p,'Berkeley-Five/'+str(p.relative_to(root)))
with zipfile.ZipFile(path) as z:
    assert z.testzip() is None
    assert z.read('Berkeley-Five/Boffa/BerkeleyConstruction.lean')==(root/'Boffa/BerkeleyConstruction.lean').read_bytes()
    assert z.read('Berkeley-Five/verification/current/checks.json')==(checks/'checks.json').read_bytes()
    print(len(z.namelist()),path,path.stat().st_size,digest(path),hashlib.md5(path.read_bytes()).hexdigest())
