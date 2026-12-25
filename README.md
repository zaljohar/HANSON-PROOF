# Boffa Lean 4 • checkpoint 46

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
