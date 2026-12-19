"""Check the linux x86_64 4.36.0 tools against a downloaded upstream release."""
import hashlib, os, subprocess, sys, tarfile
from pathlib import Path
def sha(stream):
    h=hashlib.sha256()
    for chunk in iter(lambda:stream.read(2**20), b''): h.update(chunk)
    return h.hexdigest()
archive=Path(sys.argv[1])
sdk=Path(subprocess.check_output(['lean','--print-prefix'], text=True).strip())
expected='2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
with archive.open('rb') as f: actual=sha(f)
if expected!=actual: sys.exit('Lean SDK archive checksum mismatch')
print(actual,'lean-4.36.0-linux.tar.zst',flush=True)
needed={'bin/'+n for n in ['lean','leanexport','lake','leanchecker','leanchecker-paranoid','con-leche','con-ron','nanoda_bin','lean4lean']}
needed.update('lib/lean/'+n for n in ['libLake_shared.so','libleanshared.so','libleanshared_1.so','libleanshared_2.so','libInit_shared.so'])
found=set()
with subprocess.Popen(['zstd','-dc',str(archive)],stdout=subprocess.PIPE) as z:
    with tarfile.open(fileobj=z.stdout,mode='r|') as t:
        for member in t:
            rel=member.name.partition('/')[2]
            if rel not in needed: continue
            a=sha(t.extractfile(member))
            with (sdk/rel).open('rb') as f: b=sha(f)
            if a!=b: sys.exit('File mismatch '+rel)
            print(b,rel,flush=True)
            found.add(rel)
    z.stdout.read()
    if z.wait(): sys.exit('zstd failed')
if needed!=found: sys.exit('Missing '+str(needed-found))
print('All listed files match the release archive.')
