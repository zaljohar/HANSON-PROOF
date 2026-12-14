import Boffa.InternalRawForcing

/-!
# Transport of the actual recursive atomic forcing clauses

This module proves the algebraic part of symmetry for the clauses used by the
full ground-coded hereditary set-name forcing. It works directly with
`RawMemberOf`, `RawSubsetOf`, and `RawEqualityOf` rather than the toy
finite-rank datatype. The required condition and name renamings are supplied
as equivalences together with explicit preservation of their structure.

Crucial boundary: it does NOT yet construct the internal ground-coded name
renaming, nor prove that the greatest postfixed equality relation `Eqv`
is invariant. These are the remaining obligations for instantiation.
-/

namespace Boffa.InternalAtomicSymmetry

open Boffa.InternalSetNameForcingFormulas
  Boffa.InternalNameRelations Boffa.InternalFunctions Boffa.InternalFunctionFormulas

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Exact algebraic data needed for transporting the atomic clauses.
The name equivalence must eventually be produced by *internal* recursion
on the hereditary names; it is not postulated to be a membership
isomorphism of the ground universe. -/
structure Data (E : M → M → Prop) (P r : M) where
  conditions : M ≃ M
  names : M ≃ M
  condition_mem : ∀ p : M, E (conditions p) P ↔ E p P
  condition_le : ∀ p q : M,
    Rel E r (conditions p) (conditions q) ↔ Rel E r p q
  child : ∀ τ ρ p : M,
    Rel E (names τ) (names ρ) (conditions p) ↔ Rel E τ ρ p

/-- A ternary relation is equivariant with respect to both actions. -/
def Equivariant (d : Data E P r) (Q : M → M → M → Prop) : Prop :=
  ∀ p a b : M, Q (d.conditions p) (d.names a) (d.names b) ↔ Q p a b

/-- The raw recursive membership clause transports exactly. -/
theorem rawMember_transport (d : Data E P r)
    (Q : M → M → M → Prop) (hQ : Equivariant d Q)
    (p a b : M) :
    RawMemberOf E P r Q (d.conditions p) (d.names a) (d.names b) ↔
      RawMemberOf E P r Q p a b := by
  constructor
  · intro h q hq hqp
    have hqm : E (d.conditions q) P := (d.condition_mem q).mpr hq
    have hqpm : Rel E r (d.conditions q) (d.conditions p) :=
      (d.condition_le q p).mpr hqp
    obtain ⟨t, ht, htq, c, s, hs, hchild, hts, hqc⟩ :=
      h (d.conditions q) hqm hqpm
    refine ⟨d.conditions.symm t, ?_, ?_, d.names.symm c,
      d.conditions.symm s, ?_, ?_, ?_, ?_⟩
    · exact (d.condition_mem _).mp (by simpa using ht)
    · exact (d.condition_le _ _).mp (by simpa using htq)
    · exact (d.condition_mem _).mp (by simpa using hs)
    · exact (d.child _ _ _).mp (by simpa using hchild)
    · exact (d.condition_le _ _).mp (by simpa using hts)
    · exact (hQ _ _ _).mp (by simpa using hqc)
  · intro h q hq hqp
    have hq0 : E (d.conditions.symm q) P := by
      apply (d.condition_mem _).mp
      simpa using hq
    have hqp0 : Rel E r (d.conditions.symm q) p := by
      apply (d.condition_le _ _).mp
      simpa using hqp
    obtain ⟨t, ht, htq, c, s, hs, hchild, hts, hqc⟩ :=
      h (d.conditions.symm q) hq0 hqp0
    refine ⟨d.conditions t, (d.condition_mem t).mpr ht,
      ?_, d.names c, d.conditions s, (d.condition_mem s).mpr hs,
      ?_, ?_, ?_⟩
    · simpa using (d.condition_le t (d.conditions.symm q)).mpr htq
    · exact (d.child _ _ _).mpr hchild
    · exact (d.condition_le t s).mpr hts
    · exact (hQ _ _ _).mpr hqc

/-- Forced inclusion transports, using the already proved membership clause. -/
theorem rawSubset_transport (d : Data E P r)
    (Q : M → M → M → Prop) (hQ : Equivariant d Q)
    (p a b : M) :
    RawSubsetOf E P r Q (d.conditions p) (d.names a) (d.names b) ↔
      RawSubsetOf E P r Q p a b := by
  constructor
  · intro h c s hs hchild q hq hqp hqs
    have hs' : E (d.conditions s) P := (d.condition_mem s).mpr hs
    have hc' : Rel E (d.names a) (d.names c) (d.conditions s) :=
      (d.child a c s).mpr hchild
    have hq' : E (d.conditions q) P := (d.condition_mem q).mpr hq
    have hqp' : Rel E r (d.conditions q) (d.conditions p) :=
      (d.condition_le q p).mpr hqp
    have hqs' : Rel E r (d.conditions q) (d.conditions s) :=
      (d.condition_le q s).mpr hqs
    exact (rawMember_transport d Q hQ q c b).mp
      (h (d.names c) (d.conditions s) hs' hc'
        (d.conditions q) hq' hqp' hqs')
  · intro h c s hs hchild q hq hqp hqs
    have hs' : E (d.conditions.symm s) P := by
      apply (d.condition_mem _).mp
      simpa using hs
    have hc' : Rel E a (d.names.symm c) (d.conditions.symm s) := by
      apply (d.child a (d.names.symm c) (d.conditions.symm s)).mp
      simpa using hchild
    have hq' : E (d.conditions.symm q) P := by
      apply (d.condition_mem _).mp
      simpa using hq
    have hqp' : Rel E r (d.conditions.symm q) p := by
      apply (d.condition_le _ _).mp
      simpa using hqp
    have hqs' : Rel E r (d.conditions.symm q) (d.conditions.symm s) := by
      apply (d.condition_le _ _).mp
      simpa using hqs
    have hh := h (d.names.symm c) (d.conditions.symm s) hs' hc'
      (d.conditions.symm q) hq' hqp' hqs'
    have ht := (rawMember_transport d Q hQ (d.conditions.symm q) (d.names.symm c) b).mpr hh
    rw [d.conditions.apply_symm_apply, d.names.apply_symm_apply] at ht
    exact ht

/-- The recursive equality clause (mutual forced inclusion) transports. -/
theorem rawEquality_transport (d : Data E P r)
    (Q : M → M → M → Prop) (hQ : Equivariant d Q)
    (p a b : M) :
    RawEqualityOf E P r Q (d.conditions p) (d.names a) (d.names b) ↔
      RawEqualityOf E P r Q p a b := by
  exact and_congr (rawSubset_transport d Q hQ p a b)
    (rawSubset_transport d Q hQ p b a)

end Boffa.InternalAtomicSymmetry
