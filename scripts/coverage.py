"""Cross-check the module inventory against the literal export prior to replay."""
import json,hashlib,collections,sys
from pathlib import Path
e=Path('evidence')
src=Path('.lake/AllBoffa.ndjson')
rs=[json.loads(l) for l in (e/'module-roots.jsonl').read_text().splitlines()]
modules=set((e/'modules.txt').read_text().splitlines())
needed={'Boffa.'+p.stem for p in Path('Boffa').glob('*.lean')}
assert modules==needed|{'Boffa'} and len(needed)==336
assert {r['module'] for r in rs}==needed
safe=[r for r in rs if r['kind']=='safe']
roots={tuple(r['name']) for r in safe}
repeats=collections.Counter(tuple(r['name']) for r in safe)
dup=[dict(name=list(n),count=k) for n,k in repeats.items() if k>1]
assert all(r["theorem"] for r in safe if repeats[tuple(r["name"])]>1)
names={0:()}
included=set()
counts=collections.Counter()
parts=collections.Counter()
ax=set()
digest=hashlib.sha256()
with src.open('rb') as f:
    for l in f:
        digest.update(l)
        a=json.loads(l)
        if 'in' in a:
            part=a.get('num',a.get('str'))
            names[a['in']]=names[part['pre']]+(part.get('str',part.get('i')),)
        if 'ie' in a or 'il' in a or 'in' in a or 'meta' in a: continue
        for k,d in a.items():
            counts[k]+=1
            if k=='inductive':
                for group in ['types','ctors','recs']:
                    parts[group]+=len(d[group])
                    included.update(names[t['name']] for t in d[group])
            elif k in ['axiom','def','thm','quot','opaque']:
                name=names[d['name']]
                included.add(name)
                if k=='axiom': ax.add(name)
            else: sys.exit('Unrecognized export record '+k)
assert ax=={('propext',),('Classical','choice'),('Quot','sound')},ax
absent=roots-included
if absent: sys.exit('Missing roots: '+str(list(absent)[:8]))
record=dict(records=dict(counts),inductive_groups=dict(parts),module_count=len(modules),component_count=len(needed),by_kind=dict(collections.Counter(r['kind'] for r in rs)),safe_entries=len(safe),selected_unique=len(roots),theorems=len({tuple(r['name']) for r in safe if r['theorem']}),internal=len({tuple(r['name']) for r in safe if r['internal']}),repeated_names=dup,missing=len(absent),including_dependencies=len(included),axioms=sorted('.'.join(x) for x in ax),export_bytes=src.stat().st_size,export_sha256=digest.hexdigest())
print(json.dumps(record,indent=2))
(e/'coverage.json').write_text(json.dumps(record,indent=2)+'\n')
