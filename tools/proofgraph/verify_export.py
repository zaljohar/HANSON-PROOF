#!/usr/bin/env python3
"""Cross-check direct graph edges against the repository's Lean 4.19 export.

Usage: python3 verify_export.py safe.ndjson rows.ndjson

Run export.sh first. ExportAll.lean drives the bundled NDJSON writer on all
safe Boffa declarations. Here the expression DAG is decoded directly in Python,
independent of Extract.lean. This checks graph accuracy, not kernel acceptance.
"""

import argparse
import hashlib
import json
import re
from array import array
from pathlib import Path


# Lean 4.19 Init.Meta (isIdFirst, isIdRest and Name.toString).
# Keep numeric components distinct from strings when removing private prefixes.
_LETTERS = (
    r"A-Za-z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2"
    r"\u03a4-\u03a9\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f"
    r"\U0001d49c-\U0001d59f"
)
_ID = re.compile(
    rf"[{_LETTERS}][{_LETTERS}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]*"
)


def _render(parts):
    last = next((p for p in reversed(parts) if isinstance(p, str)), "")
    raw = (last in ("_hyg", "_inaccessible") or "✝" in last
           or str(parts[0]).startswith(("?", "#")))
    return ".".join(
        str(p) if raw or isinstance(p, int) or _ID.fullmatch(p) or "»" in p
        else f"«{p}»" for p in parts
    )


def _project(parts):
    if parts[0] == "_private":
        for i, part in enumerate(parts):
            if isinstance(part, int):
                if part == 0:
                    parts = parts[i + 1:]
                break
    return bool(parts) and parts[0] == "Boffa"


_FIELDS = {
    "app": ("fn", "arg"),
    "lam": ("type", "body"),
    "forallE": ("type", "body"),
    "letE": ("type", "value", "body"),
    "mdata": ("expr",),
    "proj": ("struct",),
    "const": (),
    # Literals have no syntactic constant occurrences. Lean's exporter may
    # separately emit support declarations for literal reduction.
    "bvar": (), "sort": (), "strVal": (), "natVal": (),
}
_KINDS = {"thm": "theorem", "def": "definition", "axiom": "axiom",
          "opaque": "opaque", "quot": "quotient"}
_BLOCK = {"types": "inductive", "ctors": "constructor", "recs": "recursor"}


class _Export:
    """Store only child links, not the expanded dependencies at every subterm."""

    def __init__(self):
        self.parts = {0: ()}
        self.names = {}
        self.declarations = {}
        self.project = set()
        self.starts = array("I", [0])
        self.links = array("i")
        self.sha = hashlib.sha256()

    def _expression(self, rec):
        index = rec.pop("ie")
        if index != len(self.starts) - 1 or len(rec) != 1:
            raise ValueError(f"Malformed or out-of-order expression {index}")
        kind, val = rec.popitem()
        for key in _FIELDS[kind]:
            child = val[key]
            if not 0 <= child < index:
                raise ValueError(f"Invalid child {child} of expression {index}")
            self.links.append(child)
        # Negative links encode constant names. Projections count the type
        # name and also descend into the structure argument.
        if kind in ("const", "proj"):
            target = val["name" if kind == "const" else "typeName"]
            if target not in self.names:
                raise ValueError(f"Unknown name index {target}")
            self.links.append(-target)
        self.starts.append(len(self.links))

    def _declaration(self, kind, info):
        key = info["name"]
        name = self.names[key]
        if name in self.declarations:
            raise ValueError(f"Duplicate exported declaration {name}")
        self.declarations[name] = kind, info
        if _project(self.parts[key]):
            self.project.add(name)

    def read(self, path):
        with Path(path).open("rb") as stream:
            for number, line in enumerate(stream, 1):
                self.sha.update(line)
                try:
                    rec = json.loads(line)
                    if number == 1:
                        if rec["meta"]["lean"]["version"] != "4.19.0":
                            raise ValueError("Expected an export from Lean 4.19.0")
                        if rec["meta"]["format"]["version"] != "3.1.0":
                            raise ValueError("Expected Lean export format 3.1.0")
                    elif "ie" in rec:
                        self._expression(rec)
                    elif "in" in rec:
                        key = rec["in"]
                        if key != len(self.parts):
                            raise ValueError(f"Malformed name index {key}")
                        val = rec.get("num") or rec["str"]
                        part = val["i"] if "i" in val else val["str"]
                        parts = self.parts[val["pre"]] + (part,)
                        self.parts[key] = parts
                        self.names[key] = _render(parts)
                    elif "il" in rec:
                        continue  # universe parameters cannot refer to constants
                    elif "inductive" in rec:
                        for tag, kind in _BLOCK.items():
                            for info in rec["inductive"][tag]:
                                self._declaration(kind, info)
                    else:
                        if len(rec) != 1:
                            raise ValueError("Unexpected export record")
                        tag, info = rec.popitem()
                        self._declaration(_KINDS[tag], info)
                except (KeyError, ValueError, IndexError, TypeError) as exc:
                    raise ValueError(f"{path}:{number}: {exc}") from exc

    def dependencies(self, root):
        if not 0 <= root < len(self.starts) - 1:
            raise ValueError(f"Missing expression {root}")
        pending = [root]
        seen = set()
        found = set()
        while pending:
            index = pending.pop()
            if index in seen:
                continue
            seen.add(index)
            for ref in self.links[self.starts[index]:self.starts[index + 1]]:
                if ref < 0:
                    found.add(self.names[-ref])
                else:
                    pending.append(ref)
        return found

    def edges(self, name):
        kind, info = self.declarations[name]
        types = self.dependencies(info["type"])
        values = set()
        extra = set()
        if kind in ("theorem", "definition", "opaque"):
            values = self.dependencies(info["value"])
        elif kind == "inductive":
            extra.update(self.names[i] for i in info["ctors"])
        elif kind == "constructor":
            # ConstantInfo.getUsedConstantsAsSet records the constructor itself.
            extra.add(name)
        elif kind == "recursor":
            extra.update(self.names[i] for i in info["all"])
            for rule in info["rules"]:
                extra.add(self.names[rule["ctor"]])
                extra.update(self.dependencies(rule["rhs"]))
        return {"typeDeps": types, "valueDeps": values, "extraDeps": extra}


def _same(label, expected, actual):
    if actual != expected:
        missing = sorted(expected - actual)
        extra = sorted(actual - expected)
        raise ValueError(
            f"{label}: missing {len(missing)} {missing[:6]!r}, "
            f"unexpected {len(extra)} {extra[:6]!r}"
        )


def verify(nodes, path):
    """Validate every project declaration and its full dependency closure.

    LeanExport emits whole inductive blocks even if only one member occurs
    in the graph. Compute reachability from the project's roots using the
    export alone, so extra exported siblings do not create spurious edges.
    """
    export = _Export()
    export.read(path)
    project = {name for name, row in nodes.items() if row["project"]}
    _same("Project declarations", export.project, project)
    report = {
        "status": "pass",
        "sha256": export.sha.hexdigest(),
        "expressions": len(export.starts) - 1,
        "exportedDeclarations": len(export.declarations),
        "projectDeclarations": len(project),
        "projectTheorems": 0,
        "theoremTypeEdges": 0,
        "theoremProofEdges": 0,
        "checkedEdges": dict.fromkeys(("typeDeps", "valueDeps", "extraDeps"), 0),
    }
    pending = list(export.project)
    checked = set()
    while pending:
        name = pending.pop()
        if name in checked:
            continue
        checked.add(name)
        if name not in nodes:
            raise ValueError(f"Missing extracted dependency {name}")
        row = nodes[name]
        kind, _ = export.declarations[name]
        if row["name"] != name or row["kind"] != kind:
            raise ValueError(f"{name}: expected {kind}, got {row['name']} ({row['kind']})")
        edges = export.edges(name)
        for category, expected in edges.items():
            if not isinstance(row[category], list):
                raise ValueError(f"{name} {category}: expected a list")
            actual = set(row[category])
            if len(actual) != len(row[category]):
                raise ValueError(f"{name} {category}: duplicate dependency")
            _same(f"{name} {category}", expected, actual)
            report["checkedEdges"][category] += len(expected)
            for dep in expected:
                if dep not in export.declarations:
                    raise ValueError(f"{name}: dependency {dep} absent from export")
                pending.append(dep)
        if kind == "theorem" and name in project:
            report["projectTheorems"] += 1
            report["theoremTypeEdges"] += len(edges["typeDeps"])
            report["theoremProofEdges"] += len(edges["valueDeps"])
    _same("Reachable declarations", checked, set(nodes))
    report["reachableDeclarations"] = len(checked)
    report["exportOnlyDeclarations"] = len(export.declarations) - len(checked)
    if not report["projectTheorems"]:
        raise ValueError("No project theorems in export")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("extract", type=Path)
    args = parser.parse_args()
    nodes = {}
    try:
        with args.extract.open("rb") as stream:
            for row in map(json.loads, stream):
                name = row["name"]
                if name in nodes:
                    raise ValueError(f"Duplicate extracted declaration {name}")
                nodes[name] = row
        report = verify(nodes, args.export)
    except (OSError, KeyError, ValueError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, sort_keys=True))
    print("EXPORT_DEPENDENCIES_PASS")


if __name__ == "__main__":
    main()
