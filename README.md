# Boffa Lean 4 • checkpoint 41

The forward theorem `Boffa.BoffaTheory.conBoffa_of_conZF` proves `Boffa.BoffaTheory.ConZF → Boffa.BoffaTheory.ConBoffa`. The syntactic converse and the countable-model automorphism theorem are also checked. See PROOF_STATUS.md for the mathematical argument, semantic audits, and verification results.

## Build and check

Use Lean 4.19.0 and its Lake on Linux. Unpack the entire archive, including the hidden .lake/packages directory. The original manifest pins Mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. The archive contains the nine pinned dependency source trees and the ProofWidgets JavaScript assets. local.json selects the bundled dependencies. Bring the pinned Lean compiler.

```sh
lean --version
python3 scripts/verify.py
```

The script builds the aggregate with Lake, checks the entry point and signatures with trust level zero, audits transitive axiom dependencies, and checks the separate component statements. It also scans project sources for proof holes and unauthorized declarations, checks local import coverage and cycles, and records source hashes. It writes receipts to verification/current.

## Main proof files

- Boffa/BoffaForward.lean proves the forward implication and the countable-model shift.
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
