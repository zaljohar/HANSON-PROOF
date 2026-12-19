"""Source and import checks adapted from the original complete verification script."""
import hashlib, re, json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_code(text):
    """Remove line comments, nested block comments and string literals."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append(" ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            out.append(" ")
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


sources = sorted((ROOT / "Boffa").glob("*.lean"))
# Check import coverage: no Boffa source module may escape the aggregate import.
modules = {"Boffa." + p.stem: p for p in sources}
modules["Boffa"] = ROOT / "Boffa.lean"
seen, todo = set(), ["Boffa"]
while todo:
    name = todo.pop()
    if name in seen:
        continue
    seen.add(name)
    for dep in re.findall(r"(?m)^import\s+(Boffa(?:\.\w+)*)\s*$",
                          modules[name].read_text()):
        if dep not in modules:
            raise SystemExit("Missing local module: " + dep)
        todo.append(dep)
missing = sorted(set(modules) - seen)
if missing:
    raise SystemExit("Aggregate import omits: " + ", ".join(missing))

forbidden = re.compile(r"\b(?:sorry|sorryAx|admit|opaque|axiom|unsafe|native_decide|implemented_by|extern)\b")
hits = []
named_theorems = 0
for path in sources + [ROOT / "Boffa.lean", ROOT / "Main.lean"]:
    code = lean_code(path.read_text())
    named_theorems += len(re.findall(r"\b(?:theorem|lemma)\s+", code))
    for match in forbidden.finditer(code):
        hits.append({"file": str(path.relative_to(ROOT)), "token": match.group(),
                     "line": code.count("\n", 0, match.start()) + 1})
if hits:
    raise SystemExit("Forbidden source tokens: " + json.dumps(hits))

import graphlib
edges = {m: re.findall(r"(?m)^import\s+(Boffa(?:\.\w+)*)\s*$", lean_code(f.read_text())) for m,f in modules.items()}
assert len(list(graphlib.TopologicalSorter(edges).static_order())) == len(modules)

assert len(sources)==336
cfg=json.loads((ROOT/'comparator.json').read_text())
assert len(set(cfg['theorem_names']))==len(cfg['theorem_names'])==15
assert set(cfg['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'}
for f in ['ReferenceNF','Challenge','Solution','FrozenComponents','SemanticChecks','Signatures','Audit']:
    code=lean_code((ROOT/(f+'.lean')).read_text())
    if forbidden.search(code): raise SystemExit('Unexpected token in '+f)
    if f in ['Challenge','Solution']:
        assert re.findall(r'(?m)^theorem (frozen\w+)',code)==cfg['theorem_names']
base=json.loads((ROOT/'evidence/base-sha256.json').read_text())
result=dict(components=len(sources),covered=len(seen)-1,acyclic=True,named_source_theorems=named_theorems,forbidden_tokens=forbidden.pattern,hits=hits,frozen_names=cfg['theorem_names'],changed_components=[str(p.relative_to(ROOT)) for p in sources if digest(p)!=base[str(p.relative_to(ROOT))]],hashes={str(p.relative_to(ROOT)):digest(p) for p in sources+sorted(ROOT.glob("*.lean"))+[ROOT/k for k in ["lake-manifest.json","lean-toolchain","lakefile.toml","comparator.json"]]})
assert named_theorems==3519
(ROOT/'evidence/source-scan.json').write_text(json.dumps(result,indent=2)+'\n')
print(len(sources),'components,',len(result['changed_components']),'changed,',named_theorems,'named source theorems,',len(hits),'forbidden source tokens, 15 targets.')
