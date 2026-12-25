# Boffa Lean 4 • checkpoint 46

**Jump to:** [Standalone verification document](VERIFICATION.md) · [About the Lean project](#about-the-lean-project) · [Build and check](#build-and-check) · [Main proof files](#main-proof-files)

## Formal verification and further mathematical corroboration

The original four-page LLM-generated argument communicated to me by James E. Hanson has been developed into a detailed, self-contained proof and formalized end-to-end in Lean 4. The formalization preserves the original mathematical strategy, supplies omitted technical justifications, particularly in the finite-support argument of Lemma 2, and employs an alternative ultrapower construction of the automorphism for convenience of formalization. It additionally establishes the corollary

$$
\mathrm{Con}(\mathrm{ZF})\Longrightarrow\mathrm{Con}(\mathrm{NF}).
$$

The formalization has undergone extensive computational, mathematical and adversarial verification.

### 1. Lean kernel verification — 🟢 PASS

All 336 project modules successfully compiled under Lean 4.36.0 at `--trust=0`, with no proof holes or additional axioms beyond the three standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

### 2. Five verification locks — 🟢 ALL PASSED

| Lock | Verification | Result |
|---|---|---|
| 1 | Exact comparison of all 15 frozen mathematical statements | 🟢 PASS |
| 2 | Lean default and paranoid kernels | 🟢 PASS |
| 3 | Con-leche | 🟢 PASS |
| 4 | Con-ron | 🟢 PASS |
| 5 | NanoDa and Lean4Lean | 🟢 PASS |

All six unmodified checkers accepted both the statement comparison and the complete project export encompassing **21,783 names**, including dependencies.

### 3. Seven semantic audits — 🟢 ALL PASSED

| Audit | Subject | Result |
|---|---|---|
| D1 | Language Fidelity | 🟢 PASS |
| D2 | Axiom Fidelity | 🟢 PASS |
| D3 | Full Axiom Schemes | 🟢 PASS |
| D4 | One Model and One External Automorphism | 🟢 PASS |
| D5 | Internal Induction and Recursion | 🟢 PASS |
| D6 | Axioms and Transitive Dependencies | 🟢 PASS |
| D7 | Syntactic Relative Consistency | 🟢 PASS |

Additional adversarial tests successfully rejected ten deliberately altered mathematical statements.

### 4. Exhaustive cross-AI mathematical examination — 🟢 PASS

Claude Code conducted a separate, exhaustive, unsampled, line-by-line mathematical examination of the original Lean 4.19.0 forward proof of Boffa's conjecture.

| Material examined | Coverage | Result |
|---|---|---|
| Relevant modules | 265/265 | 🟢 100% |
| Source declarations | 4,713/4,713 | 🟢 100% |
| Proof bodies | 4,434/4,434 | 🟢 100% |
| Mathematical source lines | 35,669/35,669 | 🟢 100% |
| Compiler-generated declarations in scope | 2,726/2,726 | 🟢 100% |
| Substantive mathematical obligations | 289/289 | 🟢 100% |

The examination reported **no mathematical error, hidden hypothesis, circular argument or semantic discrepancy affecting the theorem**, satisfying all sixteen of its predefined acceptance criteria.

### 5. Comparison with previously documented verification failures

The following table compares the verification safeguards employed here with three documented examples illustrating limitations of machine verification.

| Verification | [Collatz](https://leodemoura.github.io/blog/2026-8-1-postmortem-for-kernel-soundness-bug-14576/) | [Goldbach](https://www.preprints.org/manuscript/202612.0461) | [Erdős 480](https://github.com/google-deepmind/formal-conjectures/issues/1282) | Hanson–Boffa |
|---|---|---|---|---|
| Lean kernel acceptance | 🟢 | 🟢 | 🟢 | 🟢 |
| All six checker configurations | — | 🟢 | — | 🟢 |
| Fifteen frozen statement comparisons | — | — | — | 🟢 |
| Seven semantic audits | — | — | — | 🟢 |
| Exhaustive cross-AI mathematical examination | — | — | — | 🟢 |
| Identified defect | Kernel bugs | Deliberately weakened statement | Incorrect formalization | None identified |

A dash indicates that comparable verification was not documented in the cited reports. The Goldbach example was a deliberate adversarial experiment.

### 6. Further mathematical corroboration

What I find particularly interesting is that substantially related mathematical machinery has subsequently achieved successful results through three different constructions, each subjected to extensive formal verification.

| Construction | Mathematical achievement | Verification |
|---|---|---|
| [Hanson–Boffa](https://github.com/zaljohar/HANSON-PROOF) | A cardinal-shifting automorphism of a model of ZF | 🟢 PASS |
| [Tangled Type Theory](https://github.com/zaljohar/TTT) | A model of TTT yielding a model of NF | 🟢 PASS |
| [Direct ZF_F construction](https://github.com/zaljohar/ZF_F) | A model satisfying the seven external F axioms | 🟢 PASS |

The subsequent [ZC development](https://github.com/zaljohar/ZF_F/tree/zc-sandbox-audit/ZC-Sandbox) explicitly establishes

$$
\mathrm{ZC}\vdash\mathrm{Con}(\mathrm{NF}).
$$

**The TTT and ZC-to-NF developments have themselves passed the same five-lock verification framework, all six kernel checks, seven construction-specific semantic audits and additional adversarial tests.** The exhaustive Claude examination described above remains specific to the original Hanson–Boffa forward proof.

The corresponding successful verification runs are available below.

- 🟢 [Hanson–Boffa verification](https://github.com/zaljohar/HANSON-PROOF/actions/runs/50453304006)
- 🟢 [TTT verification](https://github.com/zaljohar/TTT/actions/runs/50393955128)
- 🟢 [Direct ZF_F verification](https://github.com/zaljohar/ZF_F/actions/runs/50395023899)
- 🟢 [ZC-to-NF verification](https://github.com/zaljohar/ZF_F/actions/runs/50395023827)
- 🟢 [Additional NF encoding audit](https://github.com/zaljohar/ZF_F/actions/runs/50395023828)

These developments share fundamental mathematical techniques involving colored graphs, finite supports, symmetry, equivariance and model-theoretic transfer.

Particularly interesting is that the direct ZF_F construction dispenses with both the global Boffa automorphism and tangled type theory.

Their successful adaptation to substantially different mathematical requirements, accompanied by comparable levels of rigorous formal verification, provides two complementary forms of corroboration — **convergence upon the consistency of NF and robustness of the underlying mathematical method**.

Although their shared mathematical and computational machinery limits their independence, I regard their collective success as additional evidence supporting the original construction.

### 7. Overall assessment — 🟢 PASS

The cumulative verification and mathematical corroboration provide exceptionally strong grounds for confidence in these results. No specific unresolved mathematical defect has been identified.

I am unaware of a documented mathematical proof that has undergone a comparable combination of multi-kernel verification, extensive semantic auditing and exhaustive cross-AI mathematical examination and has subsequently been established as fundamentally defective.

This observation supplies no statistically calibrated probability of correctness. The semantic examinations were AI-assisted, and independent human mathematical refereeing remains desirable.

### Proofs and verification records

- [Original four-page proof](https://github.com/zaljohar/HANSON-PROOF/blob/main/paper/boffa-zfc.pdf)
- [Concise audited proof of Boffa's conjecture](https://github.com/zaljohar/HANSON-PROOF/blob/main/paper/FINAL-DRAFTS-AUDITED/boffa-zf-concise.pdf)
- [Final audited 36-page mathematical proof](https://github.com/zaljohar/HANSON-PROOF/blob/main/paper/FINAL-DRAFTS-AUDITED/connf-detailed-audited.pdf)
- [Original complete Lean formalization](https://github.com/zaljohar/HANSON-PROOF/tree/complete)
- [Lean 4.36.0 formalization](https://github.com/zaljohar/HANSON-PROOF/tree/lean-4.36-paranoid)
- [Machine-verification evidence and logs](https://github.com/zaljohar/HANSON-PROOF/tree/lean-4.36-paranoid/evidence)

*This update was drafted with the assistance of ChatGPT-Codex. The additional cross-AI mathematical examination was conducted using Claude Code.*

**MathOverflow:** [question](https://mathoverflow.net/q/516329/95347) · [comment](https://mathoverflow.net/questions/516329/can-we-have-an-external-automorphism-that-sends-the-cardinality-of-a-set-to-the?noredirect=1#comment1356788_516329)

---

## About the Lean project

The forward theorem `Boffa.BoffaTheory.conBoffa_of_conZF` proves `Boffa.BoffaTheory.ConZF → Boffa.BoffaTheory.ConBoffa`. The checked consequences include the countable-model automorphism, the syntactic converse, and the failure of Separation with the automorphism graph. On a particular internal set, the graph is undefinable by pure membership formulas with parameters and has no representation by a set in the model. The same automorphism advances a strictly increasing orbit of internal Scott cardinals indexed by all external integers. The proof report and semantic probes give the exact statements. [Proof status](PROOF_STATUS.md) · [Semantic audit](SEMANTIC_AUDIT.md)
> **New to the proof?** Start with the [pedagogical walkthrough](paper/pedagogical.pdf), a step-by-step dialogue explaining the main ideas. It is an AI-assisted explanation, not part of the verified proof.
## [Explore the ZF proof graph](https://zaljohar.github.io/HANSON-PROOF/main/)

**Con(ZF) → Con(Boffa)** starts with the consistency of ZF as the only explicit hypothesis. The proof derives Con(ZFC) along the way. [Follow the proof](https://zaljohar.github.io/HANSON-PROOF/main/#overview), [trace its foundations](https://zaljohar.github.io/HANSON-PROOF/main/#foundation) or [inspect the separate converse](https://zaljohar.github.io/HANSON-PROOF/main/#deps/Boffa.BoffaTheory.conZF_of_conBoffa). The [graph generator](tools/proofgraph/) checks the dependencies against a second Lean export on every build. The [Berkeley graph](https://zaljohar.github.io/HANSON-PROOF/) remains at the original address.

## Build and check

Use Lean 4.19.0 and its Lake on Linux. The version and the Mathlib revision are pinned by `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

```sh
lean --version
python3 scripts/verify.py
```

This repository includes the nine pinned dependency source trees under `.lake/packages/`, including Mathlib and the built ProofWidgets JavaScript assets. The verifier detects these sources and selects `local.json`. Extract the entire archive, including `.lake/packages/`, when using a standalone checkpoint ZIP.

The **Verify Boffa** GitHub Actions workflow runs the same verifier on Linux with Lean 4.19.0 and checks that it used the bundled dependencies. The workflow uploads the native verification receipts from successful runs. [GitHub Actions](https://github.com/zaljohar/HANSON-PROOF/actions/workflows/verify.yml)

The script builds the aggregate with Lake, checks the entry point and signatures with trust level zero, audits transitive axiom dependencies, and checks the frozen component statements and semantic interfaces. It also scans project sources for proof holes and unauthorized declarations, checks local import coverage and cycles, and records source hashes. It writes receipts to verification/current.

The tracked receipts in this source checkout record checkpoint 41. Run the verifier to generate receipts for the current tree. Checkpoint 46 has the independent checker logs and exports. [Download the complete checkpoint 46 archive](https://drive.google.com/uc?export=download&id=15aDsCIR9Mbi3R_kUt-sQofhhNd--UJob)

## Main proof files

- Boffa/BoffaForward.lean proves the forward implication and the countable-model shift.
- Boffa/BoffaDiagonal.lean derives the failure of an explicit Separation instance with the automorphism graph and proves its negation in the object calculus.
- Boffa/BoffaGraphUndefinability.lean proves that on one internal set the automorphism graph has neither a pure definition with parameters nor a representation by a set in the model.
- Boffa/BoffaScottOrbit.lean proves internal Cantor strictness and derives a bi-infinite Scott-cardinal orbit in one countable model from Con(ZF).
- Boffa/BoffaConsistency.lean gives the exact syntactic target and equivalent countable-model statement, including the converse.
- Boffa/LemmaTwo.lean proves that every relevant trace has finite ground support.
- Boffa/InternalTreeFiniteAgreement.lean proves Lemma 1’s finite agreement using the branch, its tail, and a ground-coded isomorphism between two tree cones.
- Boffa/SequenceTail.lean proves the compactness step of Lemma 1 from finite agreement.
- Boffa/InternalHierarchyZF.lean proves ZF for the concrete program hierarchy. InternalHierarchySatisfaction.lean shows that the empty-seed model computes the same levels. InternalConstructibleChoice.lean proves Choice inside that model.
- Boffa/InternalGenericInvariance.lean, InternalTypeTransfer.lean and InternalForcingRecipe.lean give the type transfer from a uniformly defined ground graph.
- Boffa/InternalColors.lean gives the parameter-free color set and the rank bounds. InternalSequenceOrder.lean proves the internal neighbor-index criterion.
- Boffa/InternalVertexStage.lean constructs the staged vertices and bounds their rank. InternalColorCompatibility.lean builds the internal color compatibility relation.
- Boffa/InternalUniformGraph.lean constructs the complete ground colored graph with a parameter-free definition of its data.
- Boffa/InternalGraphAutomorphisms.lean extends each internally finite partial graph isomorphism to an actual ground automorphism.
- Boffa/InternalCopiedNeighborhoodCode.lean and InternalCopiedRecordDecoder.lean build the injection and surjection in the same copied hierarchy.
- Boffa/ManuscriptGraphShift.lean obtains Boffa consistency from finite tail agreement.
- Boffa/InternalTreeNameForcing.lean gives a full-name presentation of the ultrafilter tree forcing with internal ZFC and pure decision.

The manuscript and original finite-support proof plan are in reference.
