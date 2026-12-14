"""Create a source checkpoint including the local dependency sources."""
from pathlib import Path
import hashlib,json,zipfile,datetime,sys
root=Path(__file__).resolve().parents[1]
checks=root/'verification/current'
assert json.loads((checks/'checks.json').read_text())['native_checks']=='pass'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
hashes=json.loads((checks/'source-sha256.json').read_text())
assert {str(p.relative_to(root)) for p in (root/'Boffa').glob('*.lean')} == {name for name in hashes if name.startswith('Boffa/')}
for name,h in hashes.items():
    assert digest(root/name)==h,name
out=Path(sys.argv[1]) if len(sys.argv)>1 else root.parent
out.mkdir(parents=True,exist_ok=True)
stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
path=out/f'BoffaLean_{stamp}.zip'
files=[p for p in root.iterdir() if p.is_file() and p.suffix in {'.lean','.toml','.json','.md'}]+[root/'lean-toolchain',root/'.gitignore']
for s in ['Boffa','scripts','reference','verification/current','.lake/packages']:
    for p in (root/s).rglob('*'):
        if not p.is_file() or p.suffix in ('.olean','.ilean','.pyc'):continue
        if '.git' in p.relative_to(root/s).parts:continue
        if '.lake' in p.relative_to(root/s).parts and 'proofwidgets/.lake/build/js/' not in str(p):continue
        if s=='Boffa' and p.suffix!='.lean':continue
        files.append(p)
with zipfile.ZipFile(path,'x',zipfile.ZIP_DEFLATED,compresslevel=5) as z:
    for p in sorted(files): z.write(p,'BoffaLean/'+str(p.relative_to(root)))
with zipfile.ZipFile(path) as z:
    assert z.testzip() is None
    assert z.read('BoffaLean/Boffa/LemmaTwo.lean')==(root/'Boffa/LemmaTwo.lean').read_bytes()
    assert z.read('BoffaLean/verification/current/checks.json')==(checks/'checks.json').read_bytes()
    print(len(z.namelist()),path,path.stat().st_size,digest(path),hashlib.md5(path.read_bytes()).hexdigest())
