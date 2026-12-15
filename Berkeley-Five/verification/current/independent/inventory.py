"""Inspect the declaration names in the uncompressed static proof export."""
from pathlib import Path
import json,sys,hashlib
here=Path(__file__).resolve().parent
path=Path(sys.argv[1]) if len(sys.argv)>1 else here/"endpoints.ndjson"
names={0:""}
decls={}
axioms=[]
digest=hashlib.sha256()
with path.open('rb') as f:
    for line in f:
        digest.update(line)
        x=json.loads(line)
        if "in" in x:
            e=x.get("str") or x["num"]
            pre=names[e['pre']]
            names[x['in']]=(pre+"." if pre else "")+str(e.get("str",e.get("i")))
        for k in ("thm","def","axiom","opaque"):
            if k in x:
                n=names[x[k]['name']]
                decls[n]=k
                if k=="axiom": axioms.append(n)
targets=(here/'endpoints.txt').read_text().split()
required={"propext","Classical.choice","Quot.sound"}
if set(axioms)!=required: raise SystemExit("Axiom mismatch "+repr(axioms))
for n in targets:
    if n not in decls: raise SystemExit("Missing endpoint "+n)
for n in ["Berkeley.main","Berkeley.construction","Berkeley.consistency","Berkeley.countableShift"]:
    if decls[n]!="thm": raise SystemExit("Expected theorem "+n)
for n in ["Boffa.BoffaTheory.conBoffa_of_conZF","Boffa.BoffaTheory.countableShift_of_countableZF","Berkeley.countableShift_via_ZF","Berkeley.consistency_via_ZF"]:
    if n in decls: raise SystemExit("Unexpected dependency "+n)
if digest.hexdigest()!=(here/'endpoint-export.sha256').read_text().split()[0]:
    raise SystemExit("Proof export digest mismatch")
print("SHA-256", digest.hexdigest())
print("Axioms",sorted(axioms))
print("Endpoint count",len(targets))
for n in targets: print(decls[n],n)
print("EXPORT_INVENTORY_PASS")
