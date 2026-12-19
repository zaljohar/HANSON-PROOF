import Boffa.InternalGraphReadout
import Boffa.InternalNameEvaluation

/-!
# The actual quotient bijection enumerating all generic rows

A ground-definable assignment of row names on the actual product I × κ
gives an actual quotient function graph by the mixed-name construction.
Distinct row keys give distinct rows, so this is a bijection onto the
actual union of the copied vertex set.
-/

namespace Boffa.InternalRowEnumeration

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalRankReservoir InternalFullNameDecisions InternalGenericRows
  InternalGraphReadout InternalNameEvaluation InternalWellOrdering
  InternalUnboundedFunctions GroundNameMap GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def rowKeyName (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (k : Domain E (product hZF I (kappa hZF hAC))) : Name hZF hAC I :=
  rowName hZF hAC I (project hZF false k.val) (project hZF true k.val)

/-- Slots `[key,name,κ,P,top,one]`. -/
def rowKeyFormula : Formula 6 :=
  ((projectionAt false 2 1).and ((projectionAt true 2 0).and
    (rowCodeAt 3 1 0 4 5 6 7))).exists_.exists_

@[simp] theorem realize_rowKeyFormula (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E rowKeyFormula env ↔ ∃ x i : M,
      Projection E false (env 0) x ∧ Projection E true (env 0) i ∧
        IsRowCode E (env 3) (env 2) (env 4) (env 5) x i (env 1) := by
  simp only [rowKeyFormula, realize_exists, realize_and,
    realize_projectionAt, realize_rowCodeAt]
  rfl

noncomputable def rowKeyDefinable (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    DefinableNames Subtype.val (rowKeyName hZF hAC I) where
  arity := 4
  graph := rowKeyFormula
  params := extend (kappa hZF hAC)
    (extend (InternalManuscriptDecisions.forcing hZF hAC I).carrier
      (extend (empty hZF) (extend (InternalBitNames.one hZF) Fin.elim0)))
  graph_iff := by
    intro k ρ
    rw [realize_rowKeyFormula]
    change (∃ x i : M, Projection E false k.val x ∧ Projection E true k.val i ∧
      IsRowCode E (InternalManuscriptDecisions.forcing hZF hAC I).carrier
        (kappa hZF hAC) (empty hZF) (InternalBitNames.one hZF) x i ρ) ↔ _
    simp only [projection_iff_eq hZF, rowCode_iff_eq hZF hAC I]
    constructor
    · rintro ⟨x, i, rfl, rfl, hρ⟩
      exact hρ
    · intro hρ
      exact ⟨project hZF false k.val, project hZF true k.val, rfl, rfl, hρ⟩

noncomputable def rowFunctionName (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    Name hZF hAC I :=
  evaluationName hZF (topCondition hZF hAC I).property (rowKeyDefinable hZF hAC I)

section Interpretation

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "cl" => nameClass F G hG.filter
local notation "j" => InternalNoNewSubsets.embedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
local notation "Keys" => product hZF I (kappa hZF hAC)

noncomputable def rowFunction : Q := cl (rowFunctionName hZF hAC I)

/-- Every edge has an actual ground key and its exact generic row value. -/
theorem rel_rowFunction (a b : Q) :
    Rel EQ (rowFunction hZF hAC I G hG) a b ↔
      ∃ x i : M, E x I ∧ E i (kappa hZF hAC) ∧
        a = j (orderedPair hZF x i) ∧ b = row hZF hAC I G hG x i := by
  refine (rel_evaluationName hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) (topCondition hZF hAC I)
    (le_topCondition hZF hAC I) G hG (rowKeyDefinable hZF hAC I) a b).trans ?_
  constructor
  · rintro ⟨⟨k, hk⟩, ha, hb⟩
    obtain ⟨x, hx, i, hi, rfl⟩ := (mem_product hZF k I (kappa hZF hAC)).mp hk
    refine ⟨x, i, hx, hi, ha, ?_⟩
    simpa only [rowKeyName, project_orderedPair, Bool.false_eq_true, if_false, if_true,
      row] using! hb
  · rintro ⟨x, i, hx, hi, ha, hb⟩
    refine ⟨⟨orderedPair hZF x i,
      (mem_product hZF _ I (kappa hZF hAC)).mpr ⟨x, hx, i, hi, rfl⟩⟩, ha, ?_⟩
    simpa only [rowKeyName, project_orderedPair, Bool.false_eq_true, if_false, if_true,
      row] using! hb

theorem row_rel {x i : M} (hx : E x I) (hi : E i (kappa hZF hAC)) :
    Rel EQ (rowFunction hZF hAC I G hG) (j (orderedPair hZF x i))
      (row hZF hAC I G hG x i) :=
  (rel_rowFunction hZF hAC I G hG _ _).mpr ⟨x, i, hx, hi, rfl, rfl⟩

theorem row_functionOn :
    IsFunctionOn EQ (rowFunction hZF hAC I G hG) (j Keys) :=
  evaluation_functionOn hZF (InternalManuscriptDecisions.forcing hZF hAC I)
    (orderGraph hZF hAC I) (order_representation hZF hAC I)
    (topCondition hZF hAC I) (le_topCondition hZF hAC I) G hG
    (rowKeyDefinable hZF hAC I)

theorem row_function :
    IsFunction EQ (rowFunction hZF hAC I G hG) (j Keys)
      (rowSet hZF hAC I G hG) := by
  have hf := row_functionOn hZF hAC I G hG
  refine ⟨⟨?_, hf.2.1⟩, hf.2.2⟩
  intro z hz
  obtain ⟨a, ha, b, hp⟩ := hf.1 z hz
  obtain ⟨x, i, hx, hi, _, rfl⟩ :=
    (rel_rowFunction hZF hAC I G hG a b).mp ⟨z, hp, hz⟩
  exact ⟨a, ha, row hZF hAC I G hG x i,
    (mem_rowSet hZF hAC I G hG _).mpr ⟨x, i, hx, hi, rfl⟩, hp⟩

/-- The full internal key product and the full actual row set are bijective. -/
theorem row_bijection :
    IsBijection EQ (rowFunction hZF hAC I G hG) (j Keys)
      (rowSet hZF hAC I G hG) := by
  refine ⟨⟨row_function hZF hAC I G hG, ?_⟩, ?_⟩
  · intro a b r har hbr
    obtain ⟨x, i, hx, hi, rfl, hrxi⟩ := (rel_rowFunction hZF hAC I G hG a r).mp har
    obtain ⟨y, k, hy, hk, rfl, hryk⟩ := (rel_rowFunction hZF hAC I G hG b r).mp hbr
    obtain ⟨rfl, rfl⟩ := (row_eq_iff hZF hAC G hG hx hi hy hk).mp
      (hrxi.symm.trans hryk)
    rfl
  · intro r hr
    obtain ⟨x, i, hx, hi, rfl⟩ := (mem_rowSet hZF hAC I G hG r).mp hr
    exact ⟨j (orderedPair hZF x i), row_rel hZF hAC I G hG hx hi⟩

end Interpretation

end Boffa.InternalRowEnumeration
