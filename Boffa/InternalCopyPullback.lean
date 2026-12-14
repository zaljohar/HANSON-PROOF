import Boffa.InternalGroundFunctionPreservation

/-!
# Ground pullbacks along actual functions in the full extension

Separation forms an actual quotient pullback inside a checked subset of D.
The proved no-new-subsets theorem identifies it with a ground set. This
applies to an actual copying function once that function has been built.
No definability of an external copying map is assumed.
-/

namespace Boffa.InternalCopyPullback

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalRankReservoir InternalFullNameDecisions
  InternalNoNewSubsets GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Slots `[x,f,Z]`: the graph sends x to a member of Z. -/
def pullbackFormula : Formula 3 :=
  ((relAt 2 1 0).and (Formula.member 0 3)).exists_

@[simp] theorem realize_pullbackFormula {N : Type*} (F : N → N → Prop)
    (env : Fin 3 → N) :
    Realize F pullbackFormula env ↔
      ∃ y : N, Rel F (env 1) (env 0) y ∧ F y (env 2) := by
  simp only [pullbackFormula, realize_exists, realize_and, realize_relAt, Realize]
  rfl

theorem exists_ground_pullback (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (f Z : Carrier (atomic hZF hAC I) G hG.filter) :
    ∃ Y : M, Subset E Y X ∧ ∀ x : M, E x X →
      (E x Y ↔ ∃ y, Rel (relation (atomic hZF hAC I) G hG.filter) f
        (embedding hZF hAC I G hG x) y ∧
          relation (atomic hZF hAC I) G hG.filter y Z) := by
  let Q := relation (atomic hZF hAC I) G hG.filter
  let j := embedding hZF hAC I G hG
  have hQ : ZFModel Q := InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
  obtain ⟨B, hB⟩ := hQ.separation 2 pullbackFormula (params2 f Z) (j X)
  have hBX : Subset Q B (j X) := fun z hz => ((hB z).mp hz).1
  obtain ⟨Y, hYX, hBY⟩ := no_new_subsets hZF hAC hX G hG B hBX
  refine ⟨Y, hYX, ?_⟩
  intro x hx
  have hmem : E x Y ↔ Q (j x) B := by
    rw [hBY]
    exact (embedding_member hZF hAC I G hG x Y).symm
  refine hmem.trans ((hB (j x)).trans ?_)
  rw [realize_pullbackFormula]
  change (Q (j x) (j X) ∧ ∃ y, Rel Q f (j x) y ∧ Q y Z) ↔ _
  exact and_iff_right ((embedding_member hZF hAC I G hG x X).mpr hx)

/-- If the graph is functional, membership in the old pullback is exactly
membership of its specified copied value. Totality is unnecessary here. -/
theorem exists_ground_pullback_functional (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (f Z : Carrier (atomic hZF hAC I) G hG.filter)
    (hf : IsFunctional (relation (atomic hZF hAC I) G hG.filter) f) :
    ∃ Y : M, Subset E Y X ∧ ∀ x : M, E x X → ∀ y,
      Rel (relation (atomic hZF hAC I) G hG.filter) f
        (embedding hZF hAC I G hG x) y →
      (E x Y ↔ relation (atomic hZF hAC I) G hG.filter y Z) := by
  obtain ⟨Y, hYX, hY⟩ := exists_ground_pullback hZF hAC hX G hG f Z
  refine ⟨Y, hYX, ?_⟩
  intro x hx y hxy
  rw [hY x hx]
  constructor
  · rintro ⟨z, hxz, hz⟩
    exact (hf _ z y hxz hxy) ▸ hz
  · intro hy
    exact ⟨y, hxy, hy⟩

end Boffa.InternalCopyPullback
