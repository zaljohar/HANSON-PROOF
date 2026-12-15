#!/usr/bin/env python3
"""Reproduce the native checks of the Boffa development.

Requires the pinned Lean/Lake toolchain and the dependencies in lake-manifest.json.
The frozen-statement comparator runs here. Independent kernel checkers
are tracked separately.
"""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "verification" / "current"
OUT.mkdir(parents=True,exist_ok=True)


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
semantic_checks = Path("verification/current/semantic/SemanticChecks.lean")
bundle_manifest = ROOT / "local.json"
bundle_packages = json.loads(bundle_manifest.read_text())["packages"]
has_source_bundle = bool(bundle_packages) and all(
    (ROOT / package["dir"] / package["configFile"]).is_file()
    and not (ROOT / package["dir"] / ".git").exists()
    for package in bundle_packages
)
lake = ["lake", "--packages=local.json"] if has_source_bundle else ["lake"]
review_files = sources + [ROOT / n for n in
    ("Boffa.lean", "Main.lean", "Audit.lean", "Signatures.lean",
     "FrozenComponents.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "scripts/verify.py",
     "scripts/checkpoint.py", "local.json", ".gitignore", semantic_checks, "verification/current/independent/Routes.lean", "verification/current/independent/endpoints.txt", "verification/current/independent/frozen/Challenge.lean", "verification/current/independent/frozen/Solution.lean", "verification/current/independent/frozen/comparator.json", "verification/current/independent/check.sh", "verification/current/independent/frozen/reproduce.sh")]
review_files.extend(ROOT / name for name in (
    "verification/current/semantic/Scope.lean", "reference/boffa-two-berkeley.pdf",
    "verification/current/independent/frozen/isolated-run.sh",
    "verification/current/independent/inventory.py",
    "verification/current/independent/nanoda-config.json",
    "verification/current/statement-lock.json", "verification/current/baseline.json"))
review_files.extend([ROOT / "scripts/verify-all.sh", OUT / "lean436.patch"])
locked = json.loads((OUT / "statement-lock.json").read_text())["comparisons"]
if len(locked) != 8:
    raise SystemExit("Expected eight frozen source sections")
for entry in locked:
    text = (ROOT / entry["path"]).read_text()
    start = text.index(entry["section"])
    finish = text.index(entry["up_to_exclusive"], start)
    if hashlib.sha256(text[start:finish].strip().encode()).hexdigest() != entry["sha256"]:
        raise SystemExit("Frozen declaration changed in " + entry["path"])
print("All eight frozen source sections match", flush=True)
before = {str(p.relative_to(ROOT)): digest(p) for p in review_files}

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
result = {
    "local_import_cycles": 0,
    "frozen_source_sections_matched": len(locked),
    "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "scope": "The direct Berkeley construction, the power-set shift under ConTwo, and all imported project modules.",
    "dependency_manifest": "local.json" if has_source_bundle else "lake-manifest.json",
    "berkeley_modules": len([p for p in sources if p.stem.startswith("Berkeley")]),
    "berkeley_route_obligation": "Berkeley.construction : Berkeley.Construction, with the original type expanded in FrozenComponents.lean.",
    "component_module_count": len(sources),
    "named_source_theorems": named_theorems,
    "aggregate_import_coverage": "pass",
    "source_scan": {"status": "pass", "forbidden_tokens": forbidden.pattern, "hits": hits},
    "checks": [],
    "independent_locks": "See verification/current/independent for replay logs and static export digests.",
}


def run(label, args):
    start = time.monotonic()
    logfile = OUT / (label + ".log")
    print("Running " + " ".join(args), flush=True)
    with logfile.open("w") as log:
        process = subprocess.run(args, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
    check = {"name": label, "command": args, "exit_code": process.returncode,
             "elapsed_seconds": round(time.monotonic() - start, 3),
             "log": str(logfile.relative_to(ROOT))}
    result["checks"].append(check)
    print(label + ": exit " + str(process.returncode), flush=True)
    if process.returncode:
        print(logfile.read_text()[-7000:], flush=True)
        (OUT / "checks.json").write_text(json.dumps(result, indent=2) + "\n")
        sys.exit(process.returncode)


run("lean_version", ["lean", "--version"])
run("lake_version", ["lake", "--version"])
expected_version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
reported_version = re.search(r"Lean \(version ([^,]+),", (OUT / "lean_version.log").read_text())
if reported_version is None or reported_version.group(1) != expected_version:
    raise SystemExit(f"Verification requires Lean {expected_version} as pinned in lean-toolchain")
run("build", lake + ["--no-cache", "build"])
lean_check = lake + ["env", "lean", "--trust=0"]
run("kernel_axiom_audit", lean_check + ["Audit.lean"])
run("entry", lean_check + ["Main.lean"])
run("signatures", lean_check + ["Signatures.lean"])
run("frozen_components", lean_check + ["FrozenComponents.lean"])
run("semantic_checks", lean_check + [str(semantic_checks)])
run("scope", lean_check + ["verification/current/semantic/Scope.lean"])

run("routes", lean_check + ["verification/current/independent/Routes.lean"])
if "ROUTE_AUDIT_PASS" not in (OUT / "routes.log").read_text():
    raise SystemExit("Missing route audit receipt")

audit = (OUT / "kernel_axiom_audit.log").read_text()
if "AXIOM_AUDIT_PASS" not in audit:
    raise SystemExit("Missing successful axiom-audit receipt")
for key, value in re.findall(r"^(BOFFA_\w+)=(.*)$", audit, re.MULTILINE):
    result[key] = int(value) if value.isdigit() else value

after = {str(p.relative_to(ROOT)): digest(p) for p in review_files}
if result.get("BOFFA_AXIOMS") != "[propext, Classical.choice, Quot.sound]":
    raise SystemExit("Expected exactly the three permitted axioms")
if before != after:
    raise SystemExit("Sources changed during verification")
result["sources_unchanged_during_checks"] = True
result["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
result["native_checks"] = "pass"
(OUT / "source-sha256.json").write_text(json.dumps(after, indent=2) + "\n")
(OUT / "checks.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2), flush=True)
