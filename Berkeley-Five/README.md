# A power-set shift on Scott cardinals from two Berkeley cardinals

The entry point is [Boffa/BerkeleyConstruction.lean](Boffa/BerkeleyConstruction.lean). The main theorem gives a countable model of ZF and an external automorphism taking a Scott cardinal to the model's power cardinal. Its sole hypothesis is syntactic consistency of ZF with two Berkeley cardinals. All Separation and Replacement instances in the model use the pure membership language.

```lean
import Boffa

#check Berkeley.construction
#check Berkeley.countableShift
#print Berkeley.main
#print axioms Berkeley.main
```

The first theorem proves the [original construction statement](Boffa/BerkeleyRoute.lean). The second supplies it to the proof that previously required it as a parameter. The fully expanded conclusion appears in `Berkeley.main`. The separate theorem `Berkeley.consistency` expresses the result in the repository's proof calculus. No consistency hypothesis is claimed to be provable by Lean.

## Verification

Run the following commands from the extracted project directory with the complete Linux Lean 4.36.0 toolchain on PATH. Retain the hidden `.lake/packages` directory. The archive supplies nine pinned dependency source trees. The first build can take time if Mathlib has to be built locally.

```sh
bash scripts/verify-all.sh
```

This runs the native verifier, the 58-endpoint export check and the three-target comparison. Each Lake run requires all five bundled external checkers and the default Lean kernel. The native checks alone can be run with `python3 scripts/verify.py`. For the additional export covering all safe project declarations, run `bash verification/current/independent/whole/check.sh` after the native build.

The [independent checks guide](verification/current/independent/README.md) covers prerequisites, the separate replay download and the bubblewrap setup on hosts missing /run/user. [VERIFICATION.md](VERIFICATION.md) lists the results. The [project patch](verification/current/lean436.patch) gives the Lean changes relative to the 4.19 archive. The statement and proof in BerkeleyConstruction.lean are unchanged.

For a short check of the main declarations and the direct proof dependencies after a build, run

```sh
lake --packages=local.json env lean --trust=0 Main.lean
lake --packages=local.json env lean --trust=0 verification/current/independent/Routes.lean
```

## Reading the Lean proof alongside the PDF

The [reference PDF](reference/boffa-two-berkeley.pdf) is included. Module names in the table are relative to `Boffa/`. The names of declarations are relative to the `Berkeley` namespace.

| Paper | Main declarations | What Lean constructs |
|---|---|---|
| Introduction and §2 | `berkeley_spec`, `conTwo_iff`, `ground_inputs` | A pure sentence, its interpretation through the ground model's formula codes, and a single countable ground with both cardinals. See BerkeleyDefinition, BerkeleyTheory and BerkeleyGround. |
| §1, Lemma 1 | `finite_agreement`, `compact`, `Diagram.point`, `Diagram.union_spec`, `Diagram.extension`, `lemma_one` | Finite truth-bit colorings, Henkin compactness for two constants, one-point elementary extensions, the countable elementary union and its total automorphism. See BerkeleyAgreement, BerkeleyHenkinCompact and BerkeleyDiagram. |
| §2, Lemma 2 | `smaller_level` | Pins (δ,h) over a limit level Vβ, restricts the elementary map and takes the critical orbit. See BerkeleyVSmaller. |
| §2, rank bound and Lemma 3 | `Ranks.theta_plus_omega_lt`, `larger_level`, `fixed_below_critical` | Ordered blocks represent the rank bounds. An elementary embedding of Vη fixes Vκ pointwise and yields the measure with the required homogeneity. See BerkeleyRanks, BerkeleyVLevelLarger and BerkeleyMeasure. |
| §3, Lemma 4 | `WGraph.construct`, `WGraph.Data.simple`, `WGraph.Data.pattern`, `WGraph.finite_auto` | The graph, its rank bound, and simultaneous extensions of partial isomorphisms in both directions. The stage recursion takes place inside the ground model. |
| §4, Lemma 5 | `WGraph.Data.family`, `WGraph.Data.covers`, `WCode.separates` | The family of tagged tuples, the records used to decode supported subsets and the length, color and adjacency tests for injectivity. See BerkeleyWCode and its imports. |
| §5, Lemma 6 | `WMarginal.exists_diagram`, `Three.thin_colors`, `uniform_three` | Measures on all ground-finite ordered domains, marginal laws, and one simultaneous thinning for the three outcomes of each direct decision. See BerkeleyWMarginal, BerkeleyThinning and BerkeleyThreeDecision. |
| §6, Lemma 7 | `WForce.Diagram.projection`, `projection_comp`, `amalgamate`, `disjoint` | The full partial order, restriction and lifting, merging of orders, and compatibility for overlapping or disjoint coordinate sets. See BerkeleyWForce. |
| §6, symmetric model and Appendix A | `WGroup.presentation`, `Symmetric.System.truth`, `Symmetric.System.zfModel`, `Symmetric.Presentation.exists_extension` | The ground action, stabilizers, generic filter, hereditary names, their quotient, truth, and ZF in that quotient. See BerkeleyWGroupPresentation and BerkeleySymmetric. |
| §§6–7, names | `WNames.rows`, `WNames.copies`, `WNames.graph_and_coloring`, `WNames.family_in_model`, `WNames.full_point_index` | Distinct generic sequences, vertex sets, copies of tuples, the graph, the coloring, the single indexed family in N and the indexing maps in the full extension. |
| §7, Lemma 8 | `WTest.projected_generic`, `WTest.read_positives`, `WGroup.displace`, `Support.ground_pullback`, `WNames.lemma_eight` | The ground family of positive projections, its readout by the projected generic, groundness for both domains and finite vertex support. |
| §8 | `WNames.incidence`, `WNames.realize`, `preserve_colors`, `recover`, `conclude` | The two maps in N, preservation of the coloring property, opposite injections on power sets, Cantor–Bernstein, the Scott assignment, and the use of Lemma 1. |
| Pages 1 and 9 | `main_scope` | A separate [scope check](verification/current/semantic/Scope.lean) proves external ill-foundedness and failure of the expanded-language diagonal Separation instance for the resulting witness. |

## Representation choices

* The countable chain in §1 uses a pairing function to interleave the two countable enumerations. Each step extends the domain and the range. Equality of names in the union means eventual equality along the chain.
* Internally finite sequences and supports use the ground model's own natural numbers, which may be nonstandard. The graphs and functions used for the construction are sets in that model. The ambient list examples in BerkeleyPrikry and BerkeleyProjection are separate supporting material.
* A tree is stored using the stem and paths with their prefixes. Atomic forcing is expressed through stable predicates on conditions and the quotient of names. These predicates implement the regular-open semantics of Appendix A.
* For Lemma 8, the membership test on the projected forcing is identified with membership in the corresponding ground set of positive projections. The proof applies the direct-decision result to those coded tests and uses one simultaneous decision for the pullback. It avoids constructing a second universe of names solely to denote the intermediate extension.
* The encoding and decoding relations are collected as invariant sets of pairs of copied names. Their membership equations are proved in N. The proof therefore uses the two rules on copies directly. The copied graph and its coloring are also verified as separate conclusions.

These are choices of formal representation. The kernel checks the written statements and their proofs. The table and the original PDF provide the basis for reviewing the mathematical correspondence.

## Provenance

The PDF is the supplied document. The original ZIP exceeded the attachment transfer limit, so the supporting project was obtained from the public [HANSON-PROOF checkpoint 46](https://github.com/zaljohar/HANSON-PROOF/tree/a7714bca1a4b51cc7879e182585392bf8f683989). Its identity with the uploaded ZIP could not be established. This standalone build includes only the project modules reached from its aggregate imports. The [baseline comparison](verification/current/baseline.json) lists 226 unchanged supporting modules, 15 adapted for Lean 4.36, and 95 Berkeley modules. It does not import BoffaForward or BerkeleyCorollary. The common logic, set theory, Scott cardinal and forcing libraries remain available to the proof.
