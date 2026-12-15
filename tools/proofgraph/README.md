# ZF proof explorer

[Interactive graph](https://zaljohar.github.io/HANSON-PROOF/main/) · [Foundations](https://zaljohar.github.io/HANSON-PROOF/main/#foundation) · [Static SVG](https://zaljohar.github.io/HANSON-PROOF/main/foundations.svg) · [Audit](https://zaljohar.github.io/HANSON-PROOF/main/audit.json)

The [forward theorem](../../Boffa/BoffaForward.lean#L17) proves **Con(ZF) → Con(Boffa)**. The amber node marks the explicit premise. The green conclusion is the result under that premise. Follow the arrows from the conclusion to see which declarations its proof uses.

1. [Con(ZF) → Con(ZFC)](../../Boffa/BoffaForward.lean#L10) uses the constructible inner model.
2. [Con(ZFC) → Con(Boffa)](../../Boffa/InternalTreeFiniteAgreement.lean#L100) uses a free ultrafilter, finite agreement, and the manuscript construction.

The [converse](https://zaljohar.github.io/HANSON-PROOF/main/#deps/Boffa.BoffaTheory.conZF_of_conBoffa) is a separate theorem. The graph checks that the forward proof does not depend on it. The [Berkeley proof](https://zaljohar.github.io/HANSON-PROOF/) is a different formalization with a stronger starting assumption and a different Lean toolchain.

## Reading the graph

Select any node to inspect the declaration and its exact Lean type. The arrow in the corner opens GitHub at the checked revision. Double-click a node to list its dependencies or choose **Used by** for the reverse direction. Search by name and use the filter and page controls for large neighborhoods. Declarations without a source range link to their module.

The overview selects actual proof paths. **Foundations** shows one shortest path to each axiom and the selected theorem’s own explicit proof arguments. Intermediate premises can be proved by their callers. **Trace from Con(Boffa)** finds a path from the forward theorem to any selected dependency. The download button saves the current view as a clickable SVG.

## Verification

- [Extract.lean](Extract.lean) reads the checked Lean 4.19 environment. It starts with all safe Boffa declarations, including private and generated names, then follows all dependencies into Lean and the libraries. It separates type references, proof or definition values, and structural references such as constructors and recursor rules. A pair can have several roles.
- [export.sh](export.sh) uses the repository's independent [Lean 4.19 exporter](../../verification/current/independent/exporter/Export419.lean) with [ExportAll.lean](ExportAll.lean) to export every safe project root. [verify_export.py](verify_export.py) decodes expressions separately and checks every reachable declaration, kind, and set of direct references. The export can include extra members of declaration blocks outside the reachable graph.
- [generate.py](generate.py) checks project source hashes, native verification receipts, theorem signatures, required proof steps and the absence of the converse from the forward proof. The public counts match [Audit.lean](../../Audit.lean). Private names are counted separately. For each project declaration, transitive axiom dependencies computed from graph edges must agree with Lean.
- A verified theorem uses at most `propext`, `Classical.choice`, and `Quot.sound`. Additional axioms and their dependents have separate statuses. Any use of `sorryAx` takes precedence. Synthetic tests cover these cases. Unexpected axioms or holes in the project block publication.
- The explorer uses Graphviz and [Viz.js](https://viz-js.com/), inspired by [con-nf](https://github.com/leanprover-community/con-nf/blob/master/DependencyGraph.lean). Each site includes its machine-readable `graph.ndjson.gz`, `audit.json`, and a script-free `foundations.svg`.

## Reproduce locally

Use the official Lean 4.19.0 Linux release on PATH, Python 3.10 or newer, Graphviz, Node.js and npm. Keep the pinned source trees under `.lake/packages`. From the repository root run the following commands.

```bash
export LEAN_NUM_THREADS=4
python3 scripts/verify.py
work=$(mktemp -d)
bash tools/proofgraph/build.sh "$work"
python3 -m http.server 3817 --bind 127.0.0.1 --directory "$work/site"
```

Open `http://127.0.0.1:3817/`. For browser tests with Python Playwright and Chromium or Chrome installed, run `python3 tools/proofgraph/smoke.py http://127.0.0.1:3817/ "$(git rev-parse HEAD)"` from a second terminal in the repository.

## Publication

[Verify Boffa](../../.github/workflows/verify.yml) runs on pushes to `main` and is also called from the [Berkeley workflow](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/.github/workflows/berkeley.yml). It builds the two proofs on separate runners using the toolchain on each branch. It pins source links to the actual checkout used in each job. Both audited graphs must be present before the Pages job deploys the Berkeley graph at the existing root and the ZF graph under `main/`. The Pages environment must allow deployment from both branches.
