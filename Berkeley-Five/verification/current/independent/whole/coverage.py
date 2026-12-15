"""Count actual project declarations including members of inductive blocks."""
import sys,json,hashlib
from pathlib import Path
from collections import Counter
p=Path(sys.argv[1])
checks=json.loads(Path(sys.argv[2]).read_text())
names={0:()}
all_names=set()
counts=Counter()
axs=set()
def register(kind,record):
    name=names[record["name"]]
    if name in all_names: raise ValueError(f"Duplicate {name}")
    all_names.add(name)
    if kind=="axiom": axs.add(".".join(name))
    if name[0]=="_private":
        for i,v in enumerate(name):
            if isinstance(v,int):
                name=name[i+1:]
                break
    if name and name[0] in {"Boffa","Berkeley"}:
        counts[kind]+=1
with p.open("rb") as stream:
    for line in stream:
        if line.startswith((b'{"in":',b'{"def":',b'{"thm":',b'{"axiom":',b'{"inductive":',b'{"quot":',b'{"opaque":')):
            r=json.loads(line)
            if "in" in r:
                s=r.get("str") or r["num"]
                names[r["in"]]=names[s["pre"]]+(s.get("str",s.get("i")),)
            elif "inductive" in r:
                for k,items in r["inductive"].items():
                    for z in items: register(k,z)
            else:
                for k in ("def","thm","axiom","quot","opaque"):
                    if k in r: register(k,r[k])
print("Exported declarations including transitive dependencies",len(all_names))
print("Axioms",sorted(axs))
print("Project declarations by kind",dict(counts))
print("Project declarations",sum(counts.values()))
if axs!={"propext","Quot.sound","Classical.choice"}: raise SystemExit("Axiom mismatch")
if sum(counts.values()) != checks["BOFFA_SAFE_DECLARATIONS"]: raise SystemExit("Declaration count mismatch")
if counts["thm"] != checks["BOFFA_THEOREM_CONSTANTS"]: raise SystemExit("Theorem count mismatch")
print("COVERAGE_PASS")
