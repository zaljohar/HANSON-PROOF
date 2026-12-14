import Boffa.InternalCopiedTuples
import Boffa.InternalSetNameChoice
import Boffa.InternalFiniteLabelRecovery

/-!
# Simultaneous established extension, copying, and recovery results

Every field below concerns the same exact manuscript forcing, the same
supplied ground-generic filter, the same full actual-name quotient, and
the same constructed check embedding. The theorem derives every field
from the existing constructions. None is an interface assumed of a caller.

The existential wrapper constructs one generic when the ground carrier is
externally countable. Ground membership may be externally ill-founded and
its finite lengths externally nonstandard.

This bundle does not construct the special manuscript graph or its U_u,
the L(A) hierarchy, an internal satisfaction/evaluation system, symmetry
lifts, or a finite stabilizer. It is not the complete manuscript Lemma 2
or a consistency interpretation.
-/

namespace Boffa.InternalManuscriptExtension

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalWellOrdering InternalChoice InternalRankReservoir
  InternalFiniteSequences InternalFullNameDecisions InternalNoNewSubsets
  InternalCopiedGraph InternalCopiedTuples GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

section FixedGeneric

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => embedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

/-- The exact simultaneous scope established for this constructed quotient.
All quantifiers use this same quotient, filter and ground embedding. -/
structure Established : Prop where
  zfc : ZFCModel EQ
  embedding_injective : Function.Injective j
  embedding_membership : ∀ x y : M, EQ (j x) (j y) ↔ E x y
  embedding_initial : ∀ X : M, ∀ z : Q,
    EQ z (j X) ↔ ∃ x : M, E x X ∧ z = j x
  ordinals_old : ∀ α : Q, IsOrdinal EQ α →
    ∃ β : M, IsOrdinal E β ∧ α = j β
  subsets_preserved : ∀ X : M, Subset E X (reservoir hZF) → ∀ z : Q,
    Subset EQ z (j X) → ∃ Y : M, Subset E Y X ∧ z = j Y
  short_functions_old : ∀ α T : M, E α (kappa hZF hAC) → ∀ f : Q,
    IsFunction EQ f (j α) (j T) →
      ∃ g : M, IsFunction E g α T ∧ f = j g
  finite_sequences_preserved : ∀ T : M,
    finiteSequences hQ (j T) = j (finiteSequences hZF T)
  copy_bijection : IsBijection EQ (copyFunction hZF hAC I G hG)
    (j I) (vertexSet hZF hAC I G hG)
  tuple_copy_bijections : ∀ U : M, Subset E U I →
    IsBijection EQ (tupleCopy hZF hAC I G hG U)
      (j (finiteSequences hZF U)) (copiedTupleSet hZF hAC I G hG U)
  ground_tuple_pullbacks : ∀ U : M, Subset E U I →
    Subset E U (reservoir hZF) → ∀ Z : Q,
      ∃ Y : M, Subset E Y (finiteSequences hZF U) ∧
        ∀ s : M, IsFiniteSequence E s U → ∀ t : Q,
          Rel EQ (tupleCopy hZF hAC I G hG U) (j s) t → (E s Y ↔ EQ t Z)
  finite_labels_old : ∀ C : M, ∀ f R : Q, IsFiniteSequence EQ f R →
    (∀ k y : Q, Rel EQ f k y → EQ y (j C) ∨ IsOrdinal EQ y) →
      ∃ β g : M, IsOrdinal E β ∧ IsFiniteSequence E g (binaryUnion hZF C β) ∧
        f = j g

/-- All extension, preservation, copy, pullback, and finite-label facts are
derived together. No component field is supplied as an assumption. -/
theorem established : Established hZF hAC I G hG where
  zfc := InternalSetNameChoice.manuscript_zfcModel hZF hAC I G hG
  embedding_injective := InternalNoNewSubsets.embedding_injective hZF hAC I G hG
  embedding_membership := InternalNoNewSubsets.embedding_member hZF hAC I G hG
  embedding_initial := fun X z => InternalNoNewSubsets.member_embedding hZF hAC I G hG z X
  ordinals_old := InternalOrdinalPreservation.manuscript_ordinal_is_ground hZF hAC I G hG
  subsets_preserved := fun _ hX z hz =>
    InternalNoNewSubsets.no_new_subsets hZF hAC hX G hG z hz
  short_functions_old := fun _ T hα f hf =>
    InternalGroundFunctionPreservation.no_new_short_functions hZF hAC hα T G hG f hf
  finite_sequences_preserved := fun T =>
    (InternalGroundFunctionPreservation.preserved_finiteSequences hZF hAC I T G hG).symm
  copy_bijection := InternalCopiedGraph.copy_bijection hZF hAC I G hG
  tuple_copy_bijections := fun _ hU =>
    InternalCopiedTuples.tupleCopy_bijection hZF hAC I G hG hU
  ground_tuple_pullbacks := fun _ hUI hUD Z =>
    InternalCopiedTuples.exists_ground_tuple_pullback hZF hAC I G hG hUI hUD Z
  finite_labels_old := fun C f R hfinite hlabels =>
    InternalFiniteLabelRecovery.finite_labels_are_ground hZF hAC I C G hG f R hfinite hlabels

end FixedGeneric

/-- One constructed generic and one countable full-name quotient satisfy
the whole established bundle simultaneously. Countability is used to
produce the filter, not to replace any internal index or finite length. -/
theorem exists_manuscript_extension [Countable M] (hZF : ZFModel E)
    (hAC : Choice E) (I : M) :
    ∃ (G : Set (Condition hZF hAC I))
      (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G),
      Countable (Carrier (atomic hZF hAC I) G hG.filter) ∧ Established hZF hAC I G hG := by
  obtain ⟨G, hG⟩ := InternalManuscriptDecisions.exists_generic hZF hAC I
  exact ⟨G, hG, by infer_instance, established hZF hAC I G hG⟩

end Boffa.InternalManuscriptExtension
