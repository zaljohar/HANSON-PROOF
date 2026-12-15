# Berkeley proof explorer

[Open the graph](https://zaljohar.github.io/HANSON-PROOF/) · [Foundations](https://zaljohar.github.io/HANSON-PROOF/#foundation) · [Static SVG](https://zaljohar.github.io/HANSON-PROOF/foundations.svg) · [Audit](https://zaljohar.github.io/HANSON-PROOF/audit.json)

The explorer covers the bundled **Berkeley-Five** project on the `berkeley` branch. It starts at [`Berkeley.consistency`](../../Berkeley-Five/Boffa/BerkeleyConstruction.lean#L82), the theorem that proves **Con(ZF + two Berkeley cardinals) → Con(Boffa)**. The separate Lean 4.19 project at repository root is outside this build. The source indexing and Graphviz presentation were inspired by [con-nf](https://github.com/leanprover-community/con-nf/blob/master/DependencyGraph.lean).

## Reading the graph

The green conclusion node **Con(Boffa)** represents the conclusion of the implication. The proof applies `conBoffa_iff` to the model supplied by `Berkeley.countableShift`. The [model theorem `Berkeley.main`](https://zaljohar.github.io/HANSON-PROOF/#deps/Berkeley.main) uses the same construction and can be inspected separately.

Arrows point from a declaration to a direct reference. The overview selects real paths through the construction and manuscript lemmas. Click a node to inspect the Lean type and direct references. Double-click for the dependency view, use the reverse view to see callers, or open the source arrow. Generated declarations without Lean range information link to their module. Search includes private names. Use the page controls and filters to explore dense neighborhoods.

**Foundations** follows one shortest path per axiom. A theorem can have many paths to the same axiom. An amber node represents a local, explicit proof binder. The amber node **Con(ZF + two Berkeley cardinals)** is the hypothesis `h : Berkeley.ConTwo` of `Berkeley.consistency`. [`ConTwo`](../../Berkeley-Five/Boffa/BerkeleyTheory.lean#L67) abbreviates `Boffa.RelationalLogic.Consistent Berkeley.theoryTwo`. Click the hypothesis to inspect its exact Lean type. Hypotheses are read before unfolding type aliases, so a proposition defined as a named constant can be explored via its type references.

## How the data is checked

1. [Extract.lean](Extract.lean) reads the checked kernel environment. It starts with every safe declaration under the audited Boffa and Berkeley namespaces, including private and generated names. It walks the complete closure, including dependencies outside the project. Type, proof or definition value, and structural references are retained separately. A pair can occur in multiple categories. Structural references follow the branch's route audit, including inductive blocks, constructor self-references and recursor rules.
2. [verify_export.py](verify_export.py) decodes the official full Lean export independently. It compares every reachable declaration, kind and each set of direct references. The exporter also writes support declarations from whole blocks. Only members reachable from audited roots are graphed. The export digest must match the full replay.
3. [generate.py](generate.py) propagates axiom use through cycles. It compares the result with Lean for every project declaration and checks the route, required milestones, excluded dependencies, source hashes and native audit counts. Lean's cached constructor summaries can be partial inside a recursive block. For constructors the extractor also walks the kernel with that constructor as the root. Both lists are available in the graph data. The audit names any constructor cache differences.
4. Verified theorem constants use at most `propext`, `Classical.choice` and `Quot.sound`. Additional axioms and results using them have separate statuses. Direct or transitive `sorryAx` takes precedence. The native verification gate rejects unexpected dependencies before deployment. Synthetic tests exercise the warning cases without adding them to any proof.
5. Graphviz `dot` generates the static SVG and [Viz.js](https://viz-js.com/) renders interactive views using Graphviz in the browser. All assets ship with the site. [Verify Berkeley](../../.github/workflows/berkeley.yml) calls the [shared Pages workflow](https://github.com/zaljohar/HANSON-PROOF/blob/main/.github/workflows/verify.yml) on pushes to `berkeley`. The [Berkeley build](../../.github/workflows/build-berkeley.yml) and the [ZF graph](https://zaljohar.github.io/HANSON-PROOF/main/) run on separate runners. GitHub Pages publishes both together using **GitHub Actions** and must allow both branches.

## Local reproduction

Use the [branch prerequisites](../../README.md#verify-this-branch) plus Graphviz, Node.js, npm and Python 3.10 or later. Run from the repository root with the official Lean 4.36.0 Linux distribution on PATH.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=4
tools="$PWD/tools/proofgraph"
sha=$(git rev-parse HEAD)
work=$(mktemp -d)
npm ci --prefix "$tools" --ignore-scripts --no-fund --no-audit
python3 -m unittest discover -s "$tools"
bash scripts/prepare-berkeley.sh "$work/test"
cd "$work/test/Berkeley-Five"
if [[ ! -d /run/user ]]; then
  export COMPARATOR_BWRAP="$PWD/verification/current/independent/frozen/isolated-run.sh"
fi
bash scripts/verify-all.sh
bash verification/current/independent/whole/check.sh | tee "$work/whole.log"
export_file=$(sed -n 's/^Full proof export stored at //p' "$work/whole.log")
lake --packages=local.json env lean --trust=0 "$tools/Extract.lean" > "$work/rows.ndjson"
python3 "$tools/generate.py" --project "$PWD" --rows "$work/rows.ndjson" \
  --export "$export_file" --out "$work/site" --repo zaljohar/HANSON-PROOF --sha "$sha"
python3 -m http.server 3811 --bind 127.0.0.1 --directory "$work/site"
```

Visit `http://127.0.0.1:3811/`. For the optional browser check, use Chromium or Chrome and Python Playwright. Run `python3 tools/proofgraph/smoke.py http://127.0.0.1:3811/ "$(git rev-parse HEAD)"` from the repository in a second terminal. The site provides `graph.ndjson.gz` for machine use, `audit.json` for totals and hashes, and `foundations.dot` for alternate Graphviz layouts.
