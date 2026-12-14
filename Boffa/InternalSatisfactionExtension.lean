import Boffa.InternalManuscriptExtension
import Boffa.InternalFormulaCodePreservation
import Boffa.InternalDefinabilityAdequacy
import Boffa.InternalSatisfactionHierarchy
import Boffa.InternalDefinableOperation

/-!
# Simultaneous concrete satisfaction and hierarchy in the manuscript extension

The previous extension, copying and recovery results, the entire preserved
internal code set, concrete satisfaction, definability and all ordinal stages
below concern one fixed actual full-name quotient and one fixed generic.
Every component is derived from the constructed models, with no semantic,
representation, hierarchy or closure callback supplied by a caller.

All internal program lengths and parameter sequences are retained. Standard
formula adequacy chooses one actual ground code uniformly before its quotient
set structure and represented valuation. The concrete total stage-defining
operation is also instantiated in this same quotient.

This bundle does not assert internal finite-term representation, finite
support, symmetry lifts, equivalence to a different unspecified coding
convention, complete manuscript Lemma 2, or a consistency interpretation.
-/

namespace Boffa.InternalSatisfactionExtension

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalChoice InternalFiniteSequences InternalFormulaCodes
  InternalFullNameDecisions InternalNoNewSubsets GenericQuotient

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

/-- Standard adequacy can use one old code uniformly over all quotient set
structures, arbitrary quotient environments and their actual valuations. -/
theorem exists_ground_code_adequate {n : ℕ} (φ : Formula n) :
    ∃ e : M, IsCode E e ∧ ∀ (A : Q) (env : Fin n → Q) (s : Q),
      InternalValuations.Represents hQ A env s →
        (InternalSetSatisfaction.Sat EQ A (j e) s ↔
          InternalFormulaCompilation.RealizeWithin EQ A φ env) := by
  obtain ⟨p, hp, hsem⟩ := InternalFormulaCompilation.exists_code_adequate hQ φ
  obtain ⟨e, he, hpe⟩ := InternalFormulaCodePreservation.no_new_codes
    hZF hAC I G hG p ((mem_codes hQ p).mp hp)
  exact ⟨e, he, hpe ▸ hsem⟩

/-- The actual codes occurring in a successor-stage representation may all
be recovered in the ground model. The parameter graph stays in the quotient. -/
theorem mem_successor_iff_ground_code {A α V W z : Q}
    (hV : InternalSatisfactionHierarchy.IsLevel EQ A α V)
    (hW : InternalSatisfactionHierarchy.IsLevel EQ A (succ hQ α) W) :
    EQ z W ↔ ∃ e : M, ∃ s : Q, IsCode E e ∧ IsFiniteSequence EQ s V ∧
      InternalDefinableOperation.Value EQ A α (j e) s z := by
  rw [InternalDefinableOperation.mem_successor_iff_value hQ hV hW]
  constructor
  · rintro ⟨p, s, hp, hs, hz⟩
    obtain ⟨e, he, hpe⟩ := InternalFormulaCodePreservation.no_new_codes hZF hAC I G hG p hp
    exact ⟨e, s, he, hs, hpe ▸ hz⟩
  · rintro ⟨e, s, he, hs, hz⟩
    exact ⟨j e, s, (InternalFormulaCodePreservation.checked_code_iff hZF hAC I G hG e).mpr he,
      hs, hz⟩

/-- Every field concerns this same exact forcing, generic, quotient and
check embedding. None is a premise of the theorem establishing the record. -/
structure Established : Prop where
  previous : InternalManuscriptExtension.Established hZF hAC I G hG
  codes_preserved : j (codes hZF) = codes hQ
  ground_code_recovery : ∀ p : Q, IsCode EQ p →
    ∃! e : M, IsCode E e ∧ p = j e
  truth_sets_unique : ∀ A p : Q, IsCode EQ p →
    ∃! V : Q, InternalSetSatisfaction.IsTruthSet EQ A p V
  standard_formula_adequacy : ∀ (n : ℕ) (φ : Formula n),
    ∃ e : M, IsCode E e ∧ ∀ (A : Q) (env : Fin n → Q) (s : Q),
      InternalValuations.Represents hQ A env s →
        (InternalSetSatisfaction.Sat EQ A (j e) s ↔
          InternalFormulaCompilation.RealizeWithin EQ A φ env)
  standard_defined_subsets : ∀ (A : Q) (n : ℕ) (φ : Formula (n + 1))
      (params : Fin n → Q), (∀ i : Fin n, EQ (params i) A) →
    ∃ X : Q, EQ X (InternalSetDefinability.Def hQ A) ∧
      ∀ x : Q, EQ x X ↔ EQ x A ∧
        InternalFormulaCompilation.RealizeWithin EQ A φ (extend x params)
  definability_unique : ∀ A : Q, ∃! D : Q, InternalSetDefinability.IsDef EQ A D
  hierarchy_unique : ∀ A J : Q, IsOrdinal EQ J →
    ∃! f : Q, InternalSatisfactionHierarchy.IsHierarchy EQ A f J
  levels_unique : ∀ A α : Q, IsOrdinal EQ α →
    ∃! V : Q, InternalSatisfactionHierarchy.IsLevel EQ A α V
  levels_transitive : ∀ A α V : Q,
    InternalSatisfactionHierarchy.IsLevel EQ A α V → Transitive EQ V
  levels_increasing : ∀ A α β V W : Q,
    InternalSatisfactionHierarchy.IsLevel EQ A α V →
    InternalSatisfactionHierarchy.IsLevel EQ A β W → Subset EQ α β → Subset EQ V W
  seed_in_levels : ∀ A α V : Q,
    InternalSatisfactionHierarchy.IsLevel EQ A α V → EQ A V
  operation_unique : ∀ A α e s : Q,
    ∃! z : Q, InternalDefinableOperation.Value EQ A α e s z
  successor_representation : ∀ A α V W z : Q,
    InternalSatisfactionHierarchy.IsLevel EQ A α V →
    InternalSatisfactionHierarchy.IsLevel EQ A (succ hQ α) W →
      (EQ z W ↔ ∃ e s : Q, InternalDefinableOperation.GoodInput EQ A α e s ∧
        InternalDefinableOperation.Value EQ A α e s z)
  successor_ground_codes : ∀ A α V W z : Q,
    InternalSatisfactionHierarchy.IsLevel EQ A α V →
    InternalSatisfactionHierarchy.IsLevel EQ A (succ hQ α) W →
      (EQ z W ↔ ∃ e : M, ∃ s : Q, IsCode E e ∧ IsFiniteSequence EQ s V ∧
        InternalDefinableOperation.Value EQ A α (j e) s z)

/-- All fields are consequences of the actual constructed extension and
the concrete satisfaction, code and hierarchy definitions. -/
theorem established : Established hZF hAC I G hG where
  previous := InternalManuscriptExtension.established hZF hAC I G hG
  codes_preserved := InternalFormulaCodePreservation.preserved_codes hZF hAC I G hG
  ground_code_recovery := InternalFormulaCodePreservation.exists_unique_ground_code
    hZF hAC I G hG
  truth_sets_unique := fun A _ hp => InternalSetDefinability.code_exists_unique_truthSet hQ A hp
  standard_formula_adequacy := fun _ φ => exists_ground_code_adequate hZF hAC I G hG φ
  standard_defined_subsets := fun A _ φ params hparams =>
    InternalDefinabilityAdequacy.exists_standard_defined_subset hQ A φ params hparams
  definability_unique := InternalSetDefinability.exists_unique_Def hQ
  hierarchy_unique := fun A _ hJ => InternalSatisfactionHierarchy.exists_unique_hierarchy hQ A hJ
  levels_unique := fun A _ hα => InternalSatisfactionHierarchy.exists_unique_level hQ A hα
  levels_transitive := fun _ _ _ hV => InternalSatisfactionHierarchy.isLevel_transitive hQ hV
  levels_increasing := fun _ _ _ _ _ hV hW hαβ =>
    InternalSatisfactionHierarchy.levels_subset_of_subset hQ hV hW hαβ
  seed_in_levels := fun _ _ _ hV => InternalSatisfactionHierarchy.seed_mem_level hQ hV
  operation_unique := InternalDefinableOperation.exists_unique_value hQ
  successor_representation := fun _ _ _ _ _ hV hW =>
    InternalDefinableOperation.mem_successor_iff_good_value hQ hV hW
  successor_ground_codes := fun _ _ _ _ _ hV hW =>
    mem_successor_iff_ground_code hZF hAC I G hG hV hW

/-- The already constructed copied graph is an actual allowed starting set.
This does not assume or construct the special manuscript graph axioms. -/
theorem copied_graph_levels (R C L : M) {α : Q} (hα : IsOrdinal EQ α) :
    ∃! V : Q,
      InternalSatisfactionHierarchy.IsLevel EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L)
        α V ∧ Transitive EQ V ∧ EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) V := by
  obtain ⟨V, hV, hu⟩ := InternalSatisfactionHierarchy.exists_unique_level hQ
    (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) hα
  exact ⟨V, ⟨hV, InternalSatisfactionHierarchy.isLevel_transitive hQ hV,
    InternalSatisfactionHierarchy.seed_mem_level hQ hV⟩, fun W hW => hu W hW.1⟩

end FixedGeneric

/-- External countability constructs one generic; every field then holds
in its same countable full-name quotient. Internal finite objects are unchanged. -/
theorem exists_satisfaction_extension [Countable M] (hZF : ZFModel E)
    (hAC : Choice E) (I : M) :
    ∃ (G : Set (Condition hZF hAC I))
      (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G),
      Countable (Carrier (atomic hZF hAC I) G hG.filter) ∧ Established hZF hAC I G hG := by
  obtain ⟨G, hG⟩ := InternalManuscriptDecisions.exists_generic hZF hAC I
  exact ⟨G, hG, by infer_instance, established hZF hAC I G hG⟩

end Boffa.InternalSatisfactionExtension
