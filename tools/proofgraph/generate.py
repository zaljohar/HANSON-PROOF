"""Build a self-contained Graphviz explorer from the checked Lean environment."""
import argparse
import base64
from collections import Counter, defaultdict, deque
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from urllib.parse import quote
import xml.etree.ElementTree as ET

from verify_export import verify

HERE = Path(__file__).resolve().parent
THEORY = "Boffa.BoffaTheory."
ROOT = THEORY + "conBoffa_of_conZF"
HYPOTHESIS = THEORY + "ConZF"
CONCLUSION = THEORY + "ConBoffa"
CONVERSE = THEORY + "conZF_of_conBoffa"
CHOICE = THEORY + "conZFC_of_conZF"
FORWARD = THEORY + "conBoffa_of_conZFC"
CONCLUSION_LABEL = "Con(Boffa)"
CONSISTENCY_LABEL = "Con(ZF)"
HYPOTHESIS_LABELS = {HYPOTHESIS: CONSISTENCY_LABEL, THEORY + "ConZFC": "Con(ZFC)",
                     CONCLUSION: CONCLUSION_LABEL}
# Select endpoints for the overview. All intervening edges are computed from Lean.
OVERVIEW = [
    CHOICE, FORWARD,
    "Boffa.InternalConstructibleChoice.inner_choice",
    "Boffa.InternalFreeUltrafilter.exists_free_ultrafilter",
    "Boffa.InternalTreeBranch.finite_agreement",
    "Boffa.ManuscriptAssembly.conBoffa_of_finite_tail_agreement",
    "Boffa.SequenceCompactness.sequence_of_finite",
    "Boffa.ManuscriptAssembly.shift_from_same_type_tail",
]
PROOF_LABELS = {
    CHOICE: "Con(ZF) → Con(ZFC)", FORWARD: "Con(ZFC) → Con(Boffa)",
    CONVERSE: "Con(Boffa) → Con(ZF)",
    "Boffa.InternalConstructibleChoice.inner_choice": "Constructible choice",
    "Boffa.InternalFreeUltrafilter.exists_free_ultrafilter": "Free ultrafilter",
    "Boffa.InternalTreeBranch.finite_agreement": "Finite agreement",
    "Boffa.ManuscriptAssembly.conBoffa_of_finite_tail_agreement": "From tail agreement",
    "Boffa.SequenceCompactness.sequence_of_finite": "Sequence compactness",
    "Boffa.ManuscriptAssembly.shift_from_same_type_tail": "Same-type tail shift",
}
MILESTONES = OVERVIEW + [
    THEORY + "conZF_iff", THEORY + "conZFC_iff", THEORY + "conBoffa_iff",
    "Boffa.InternalHierarchyZF.zfModel",
    "Boffa.InternalCopiedNeighborhoodCode.exists_inner_injection",
    "Boffa.InternalCopiedRecordDecoder.exists_inner_surjection",
    "Boffa.ManuscriptAssembly.relative_target_from_codes",
    "Boffa.LemmaTwo.ground_pullback_finite_support",
]
BASE = {"Classical.choice", "propext", "Quot.sound"}
FIELDS = ("typeDeps", "valueDeps", "extraDeps")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_rows(path):
    nodes = {}
    with path.open(encoding="utf8") as src:
        for i, line in enumerate(src, 1):
            try:
                row = json.loads(line)
            except ValueError as exc:
                raise ValueError(f"Invalid extractor output on line {i}: {line[:160]}") from exc
            name = row["name"]
            require(name not in nodes, f"Duplicate declaration {name}")
            nodes[name] = row
    return nodes


def deps(row):
    return set().union(*(row[f] for f in FIELDS))


def traverse(nodes, root):
    """A breadth-first predecessor tree. Keep the original graph, including cycles."""
    parent = {root: None}
    todo = deque([root])
    while todo:
        x = todo.popleft()
        for y in sorted(deps(nodes[x])):
            if y not in parent:
                parent[y] = x
                todo.append(y)
    return parent


def status(kind, axioms):
    if "sorryAx" in axioms:
        return "sorry"
    if set(axioms) - BASE:
        return "extra" if kind == "axiom" else "conditional"
    if kind == "axiom":
        return "standard"
    return "verified" if kind == "theorem" else "definition"


def classify(nodes):
    """Propagate axioms backwards along all references, including structural cycles."""
    rev = defaultdict(list)
    for name, row in nodes.items():
        for dep in deps(row):
            require(dep in nodes, f"Unresolved edge {name} -> {dep}")
            rev[dep].append(name)
    used = defaultdict(set)
    for n, row in nodes.items():
        if row["kind"] != "axiom":
            continue
        todo = [n]
        while todo:
            x = todo.pop()
            if n not in used[x]:
                used[x].add(n)
                todo.extend(rev[x])
    for name, row in nodes.items():
        if row["project"]:
            require(set(row["axioms"]) == used[name],
                    f"Axiom mismatch for {name}: Lean {row['axioms']}, graph {used[name]}")
        row["axioms"] = sorted(used[name])
        row["status"] = status(row["kind"], used[name])


def check_conclusion(nodes):
    """Only label the verified implication with its mathematical conclusion."""
    root = nodes[ROOT]
    require(root["kind"] == "theorem" and root["status"] == "verified" and
            root["signature"] == f"{HYPOTHESIS} → {CONCLUSION}" and
            set(root["typeDeps"]) == {HYPOTHESIS, CONCLUSION} and
            [h["type"] for h in root["hypotheses"]] == [HYPOTHESIS],
            "The relative consistency statement has changed")
    require({CHOICE, FORWARD} <= set(root["valueDeps"]),
            "Missing proof steps for the consistency conclusion")


def check_audit(nodes, project):
    audit = project / "verification/current"
    checks = json.loads((audit / "checks.json").read_text())
    require(checks["native_checks"] == "pass" and checks["sources_unchanged_during_checks"],
            "Native audit did not pass")
    require(all(c["exit_code"] == 0 for c in checks["checks"]), "A native check failed")
    hashes = json.loads((audit / "source-sha256.json").read_text())
    for file, digest in hashes.items():
        require(hashlib.sha256((project / file).read_bytes()).hexdigest() == digest,
                f"Source changed since verification: {file}")
    local = [n for n, r in nodes.items() if r["project"]]
    theorems = [n for n in local if nodes[n]["kind"] == "theorem"]
    # Audit.lean tests the raw namespace. The graph additionally includes
    # private declarations whose user-facing names are in Boffa.
    public = [n for n in local if n.startswith("Boffa.")]
    require(len(public) == checks["BOFFA_SAFE_DECLARATIONS"], "Safe declaration count mismatch")
    require(sum(nodes[n]["kind"] == "theorem" for n in public) == checks["BOFFA_THEOREM_CONSTANTS"],
            "Theorem count mismatch")
    require(all(nodes[n]["status"] in {"verified", "definition"} for n in local),
            "Unexpected axiom or unproved declaration in the project")
    check_conclusion(nodes)
    zfc = THEORY + "ConZFC"
    for n, source, dest in ((CHOICE, HYPOTHESIS, zfc), (FORWARD, zfc, CONCLUSION),
                            (CONVERSE, CONCLUSION, HYPOTHESIS)):
        require(nodes[n]["signature"] == f"{source} → {dest}" and nodes[n]["status"] == "verified",
                f"Incorrect implication label for {n}")
    conclusion = traverse(nodes, ROOT)
    for name in MILESTONES:
        require(name in conclusion and nodes[name]["kind"] == "theorem", f"Missing proof step {name}")
    require(CONVERSE not in conclusion, "The forward proof now depends on the converse")
    require(set(nodes[ROOT]["axioms"]) == BASE, "Foundational assumptions changed")
    endpoints = re.findall(r"(?m)^#check\s+(Boffa\.\S+)", (project / "Main.lean").read_text())
    require(ROOT in endpoints and CONVERSE in endpoints and all(n in local for n in endpoints),
            "Missing verification target")
    return {
        "public": len(public), "private": len(local) - len(public),
        "root": ROOT, "project": len(local), "theorems": len(theorems),
        "total": len(nodes), "edges": sum(len(deps(r)) for r in nodes.values()),
        "reachable": len(conclusion), "reachableTheorems": sum(n in conclusion for n in theorems),
        "conclusion": CONCLUSION, "conclusionLabel": CONCLUSION_LABEL,
        "statement": f"{CONSISTENCY_LABEL} → {CONCLUSION_LABEL}",
        "hypotheses": nodes[ROOT]["hypotheses"], "axioms": nodes[ROOT]["axioms"],
        "hypothesisLabels": HYPOTHESIS_LABELS, "proofLabels": PROOF_LABELS,
        "statuses": dict(Counter(nodes[n]["status"] for n in local)),
        "targets": endpoints, "milestones": MILESTONES, "sourceHashes": len(hashes)
    }


def add_sources(nodes, project, url):
    packages = json.loads((project / "lake-manifest.json").read_text())["packages"]
    modules = {}
    for r in nodes.values():
        module = r["module"]
        rel = module.replace(".", "/") + ".lean"
        if module not in modules:
            modules[module] = ("", 0)
            if (project / rel).is_file():
                length = len((project / rel).read_text().splitlines())
                modules[module] = (url + "/" + quote(rel), length)
            else:
                for pkg in packages:
                    if (project / ".lake/packages" / pkg["name"] / rel).is_file():
                        base = pkg["url"].removesuffix(".git")
                        modules[module] = (f"{base}/blob/{pkg['rev']}/{quote(rel)}", 0)
                        break
                else:
                    if module.split(".")[0] in {"Init", "Lean", "Std", "Lake"}:
                        version = (project / "lean-toolchain").read_text().strip().split(":")[-1]
                        modules[module] = (f"https://github.com/leanprover/lean4/blob/{version}/src/lean/{quote(rel)}", 0)
        link, length = modules[module]
        if r["project"]:
            require(length and 0 <= r["line"] <= length, f"Invalid source for {r['name']}")
        r["source"] = link + (f"#L{r['line']}" if link and r["line"] else "")



def trace(parents, targets):
    """Union of shortest paths, without inventing edges between milestones."""
    edges = []
    included = set()
    for name in targets:
        while name not in included:
            included.add(name)
            parent = parents[name]
            if parent is None:
                break
            edges.append((parent, name))
            name = parent
    return sorted(edges)


def dot_quote(text):
    return json.dumps(text, ensure_ascii=False)


def static_graph(nodes, edges, out, statement):
    """A printable and script-free graph of the root and its foundations."""
    lines = ['digraph proof {', 'graph [ranksep=0.48,nodesep=0.26,pad=0.3,bgcolor="#fafbf9"];',
             'node [style="filled,rounded",shape=box,fontname="DejaVu Sans",fontsize=10,'
             'fontcolor="#142c3a",color="#a2b5be",margin="0.16,0.12"];',
             'edge [color="#738695",arrowsize=0.65,fontname="DejaVu Sans",fontsize=9];']
    lines.append(f'graph [labelloc=t,label={dot_quote(statement)},fontname="DejaVu Sans Bold",'
                 'fontsize=15,fontcolor="#143d38"];')
    selected = sorted({n for edge in edges for n in edge})
    colors = {"verified": "#d6f4e7", "standard": "#e9e3fa", "extra": "#ffe9b8",
              "sorry": "#ffdeda", "conditional": "#fff0dd"}
    for n in selected:
        row = nodes[n]
        fill = colors.get(row["status"], "#e5edf4")
        title = "Conclusion\n" + CONCLUSION_LABEL if n == ROOT else PROOF_LABELS.get(n, row["display"])
        lines.append(f'{dot_quote(n)} [label={dot_quote(title)},tooltip={dot_quote(n)},fillcolor="{fill}",'
                     f'URL={dot_quote(row["source"])},target="_blank"];')
    for x, y in edges:
        require(y in deps(nodes[x]), f"Nonexistent edge {x} -> {y}")
        kinds = [label for f, label in zip(FIELDS, ("type", "term", "structure")) if y in nodes[x][f]]
        lines.append(f'{dot_quote(x)} -> {dot_quote(y)} [label="{"+".join(kinds)}"];')
    h = nodes[ROOT]["hypotheses"][0]
    label = HYPOTHESIS_LABELS[h["type"]]
    lines.append(f'hyp [label={dot_quote(label)},fillcolor="#ffefca",URL={dot_quote(nodes[ROOT]["source"])},target="_blank"];')
    lines.append(f'{dot_quote(ROOT)} -> hyp [style=dashed,label="assumes"];')
    lines.append("}")
    dot = "\n".join(lines)
    (out / "foundations.dot").write_text(dot)
    svg = subprocess.check_output(["dot", "-Tsvg"], input=dot.encode())
    xml = ET.fromstring(svg)
    require({label, CONCLUSION_LABEL, statement} <= set(xml.itertext()),
            "Missing relative consistency statement in the foundation SVG")
    links = {e.get("{http://www.w3.org/1999/xlink}href") for e in xml.iter()}
    for n in selected:
        require(nodes[n]["source"] and nodes[n]["source"] in links, f"No SVG link for {n}")
    (out / "foundations.svg").write_bytes(svg)


def build_site(nodes, stats, out):
    out.mkdir(parents=True, exist_ok=True)
    parents = traverse(nodes, ROOT)
    # Put the ZF → ZFC step first, keeping every edge pointed at a dependency.
    stats["overview"] = sorted(trace(parents, OVERVIEW), key=lambda pair: pair[1] != CHOICE)
    stats["foundations"] = trace(parents, stats["axioms"])
    static_graph(nodes, stats["foundations"], out, stats["statement"])
    # Keep a portable machine-readable export and an offline copy for file:// browsers.
    raw = "".join(json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n"
                  for _, row in sorted(nodes.items())).encode()
    compressed = gzip.compress(raw, compresslevel=6, mtime=0)
    stats["graphSha256"] = hashlib.sha256(compressed).hexdigest()
    (out / "graph.ndjson.gz").write_bytes(compressed)
    (out / "audit.json").write_text(json.dumps(stats, ensure_ascii=False, indent=2) + "\n")
    (out / "graph.js").write_text("const AUDIT=" + json.dumps(stats) +
                                  ";\nconst DATA='" + base64.b64encode(compressed).decode() + "';\n")
    shutil.copytree(HERE / "web", out, dirs_exist_ok=True)
    shutil.copyfile(HERE / "node_modules/@viz-js/viz/dist/viz-global.js", out / "viz.js")
    print(json.dumps(stats, ensure_ascii=False, indent=2))
    print("GRAPH_AUDIT_PASS")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("project", "rows", "export", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--repo", required=True)
    parser.add_argument("--sha", required=True)
    args = parser.parse_args()
    require(re.fullmatch(r"[\w.-]+/[\w.-]+", args.repo), "Expected owner/repository")
    require(re.fullmatch("[0-9a-f]{40}", args.sha), "Use a complete Git commit SHA")
    nodes = read_rows(args.rows)
    classify(nodes)
    stats = check_audit(nodes, args.project)
    stats.update(repo=args.repo, sha=args.sha, export=verify(nodes, args.export))
    add_sources(nodes, args.project, f"https://github.com/{args.repo}/blob/{args.sha}")
    require(all(r["source"] for r in nodes.values()), "Missing source module")
    stats["projectLineLinks"] = sum(bool(r["line"]) for r in nodes.values() if r["project"])
    build_site(nodes, stats, args.out)


if __name__ == "__main__":
    main()
