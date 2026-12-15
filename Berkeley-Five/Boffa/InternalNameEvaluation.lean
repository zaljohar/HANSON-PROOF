import Boffa.InternalNameOperations

/-!
# Actual graphs evaluating a definable family of full ground names

A standard formula for a ground-indexed name assignment yields an actual
set of mixed ordered-pair names by Replacement. Attaching every condition
to that set produces a full name. Its generic value is an actual function
from the checked index set to the generic values of the assigned names.
No collection of arbitrary external maps and no Choice in the quotient is
used in the construction.
-/

namespace Boffa.InternalNameEvaluation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalSetNameQuotient InternalSetNameForcing
  GroundPoset GenericQuotient GroundNameMap InternalNameOperations
  InternalUnboundedFunctions

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Insert the graph slots `[x,b,parameters]` into
`[b,a,x,z,t,P,parameters]`. -/
def entryVars {n : ℕ} : Fin (n + 2) → Fin (n + 6) :=
  Fin.cases 2 (Fin.cases 0 (fun i => i.succ.succ.succ.succ.succ.succ))

/-- Slots `[x,z,t,P,parameters]`: z is the name for the pair of the
check name of x and the name assigned to x. -/
def entryFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 4) :=
  ((InternalCheckNames.checkAt 2 1 4).and
    ((φ.rename entryVars).and (orderedPairCodeAt 3 1 0 5))).exists_.exists_

@[simp] theorem realize_entryFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (env : Fin (n + 4) → M) :
    Realize E (entryFormula φ) env ↔
      ∃ a b : M, InternalCheckNames.IsCheck E (env 2) (env 0) a ∧
        Realize E φ (extend (env 0) (extend b
          (fun i => env i.succ.succ.succ.succ))) ∧
        IsOrderedPairCode E (env 3) a b (env 1) := by
  simp only [entryFormula, realize_exists, realize_and,
    InternalCheckNames.realize_checkAt, realize_rename, realize_orderedPairCodeAt]
  have henv : ∀ a b : M,
      (fun i => extend b (extend a env) (entryVars i)) =
        extend (env 0) (extend b (fun i => env i.succ.succ.succ.succ)) := by
    intro a b
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · rfl
  simp only [henv]
  rfl

noncomputable def entryName (hZF : ZFModel E) {P t D : M} (ht : E t P)
    (τ : Domain E D → Name E P) (x : Domain E D) : Name E P :=
  orderedPairName hZF P (InternalCheckNames.name hZF ht x.val) (τ x)

/-- Composition of the two unique raw-name-code operations with the
original formula remains a standard, uniquely defining formula. -/
noncomputable def entryDefinable (hZF : ZFModel E) {P t D : M} (ht : E t P)
    {τ : Domain E D → Name E P} (dτ : DefinableNames Subtype.val τ) :
    DefinableNames Subtype.val (entryName hZF ht τ) where
  arity := dτ.arity + 2
  graph := entryFormula dτ.graph
  params := extend t (extend P dτ.params)
  graph_iff := by
    intro x z
    rw [realize_entryFormula]
    change (∃ a b : M, InternalCheckNames.IsCheck E t x.val a ∧
      Realize E dτ.graph (extend x.val (extend b dτ.params)) ∧
      IsOrderedPairCode E P a b z) ↔ _
    simp only [InternalCheckNames.isCheck_iff_eq hZF, dτ.graph_iff,
      isOrderedPairCode_iff_eq hZF]
    constructor
    · rintro ⟨a, b, rfl, rfl, hz⟩
      exact hz
    · intro hz
      exact ⟨InternalCheckNames.check hZF t x.val, (τ x).val, rfl, rfl, hz⟩

/-- Replacement produces the actual ground range of a definable name
assignment. The chosen witness is unique by ground Extensionality. -/
noncomputable def nameImage (hZF : ZFModel E) {P D : M}
    {τ : Domain E D → Name E P} (dτ : DefinableNames Subtype.val τ) : M :=
  Classical.choose (exists_name_image hZF dτ)

theorem mem_nameImage (hZF : ZFModel E) {P D : M}
    {τ : Domain E D → Name E P} (dτ : DefinableNames Subtype.val τ) (y : M) :
    E y (nameImage hZF dτ) ↔ ∃ x : Domain E D, (τ x).val = y :=
  Classical.choose_spec (exists_name_image hZF dτ) y

theorem nameImage_names (hZF : ZFModel E) {P D : M}
    {τ : Domain E D → Name E P} (dτ : DefinableNames Subtype.val τ) :
    ∀ y, E y (nameImage hZF dτ) → IsName E P y := by
  intro y hy
  obtain ⟨x, rfl⟩ := (mem_nameImage hZF dτ y).mp hy
  exact (τ x).property

/-- The name whose value is the set of values of the assigned names. -/
noncomputable def familyName (hZF : ZFModel E) {P D : M}
    {τ : Domain E D → Name E P} (dτ : DefinableNames Subtype.val τ) : Name E P :=
  ⟨product hZF (nameImage hZF dτ) P,
    name_product hZF (nameImage_names hZF dτ)⟩

noncomputable def evaluationName (hZF : ZFModel E) {P t D : M} (ht : E t P)
    {τ : Domain E D → Name E P} (dτ : DefinableNames Subtype.val τ) : Name E P :=
  familyName hZF (entryDefinable hZF ht dτ)

section Interpretation

variable (hZF : ZFModel E) (S : Poset E) (r : M)
  (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
  (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
  (G : Set (Condition S)) (hG : Generic S G)

local notation "F" => atomic hZF S r horder
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "cl" => nameClass F G hG.filter
local notation "j" => InternalCheckTransport.checkEmbedding hZF S r horder t htop G hG
local notation "hQ" => InternalSetNameZF.zfModel hZF S r horder t htop G hG

/-- Every member of the interpreted range family is represented by one of
its assigned names; attaching all conditions loses no such values. -/
theorem mem_familyName {D : M} {τ : Domain E D → Name E S.carrier}
    (dτ : DefinableNames Subtype.val τ) (z : Q) :
    EQ z (cl (familyName hZF dτ)) ↔ ∃ x : Domain E D, z = cl (τ x) := by
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG.filter z
  rw [InternalNameInterpretation.generic_occurrence hZF S r horder G hG]
  constructor
  · rintro ⟨c, p, hcp, _, hac⟩
    obtain ⟨hc, _⟩ := (rel_product_iff hZF _ _ c.val p.val).mp hcp
    obtain ⟨x, hx⟩ := (mem_nameImage hZF dτ c.val).mp hc
    have hxc : τ x = c := Subtype.ext hx
    exact ⟨x, hac.trans (congrArg cl hxc).symm⟩
  · rintro ⟨x, hax⟩
    obtain ⟨p, hpG⟩ := hG.filter.nonempty
    refine ⟨τ x, p, ?_, hpG, hax⟩
    exact (rel_product_iff hZF _ _ _ _).mpr
      ⟨(mem_nameImage hZF dτ _).mpr ⟨x, rfl⟩, p.property⟩

theorem class_entryName {D : M} (τ : Domain E D → Name E S.carrier)
    (x : Domain E D) :
    cl (entryName hZF t.property τ x) = orderedPair hQ (j x.val) (cl (τ x)) :=
  class_orderedPairName hZF S r horder t htop G hG
    (InternalCheckNames.name hZF t.property x.val) (τ x)

/-- Exact membership in the actual mixed evaluation graph. -/
theorem mem_evaluationName {D : M} {τ : Domain E D → Name E S.carrier}
    (dτ : DefinableNames Subtype.val τ) (z : Q) :
    EQ z (cl (evaluationName hZF t.property dτ)) ↔
      ∃ x : Domain E D, z = orderedPair hQ (j x.val) (cl (τ x)) := by
  rw [evaluationName, mem_familyName hZF S r horder G hG]
  apply exists_congr
  intro x
  rw [class_entryName hZF S r horder t htop G hG]

/-- The graph relates precisely each checked ground index to the generic
value of its definably assigned name. -/
theorem rel_evaluationName {D : M} {τ : Domain E D → Name E S.carrier}
    (dτ : DefinableNames Subtype.val τ) (a b : Q) :
    Rel EQ (cl (evaluationName hZF t.property dτ)) a b ↔
      ∃ x : Domain E D, a = j x.val ∧ b = cl (τ x) := by
  rw [rel_iff_mem_orderedPair hQ,
    mem_evaluationName hZF S r horder t htop G hG]
  apply exists_congr
  intro x
  exact orderedPair_eq_iff hQ a b (j x.val) (cl (τ x))

include htop in
theorem evaluation_functional {D : M} {τ : Domain E D → Name E S.carrier}
    (dτ : DefinableNames Subtype.val τ) :
    IsFunctional EQ (cl (evaluationName hZF t.property dτ)) := by
  intro a b c hab hac
  obtain ⟨x, hax, hbx⟩ := (rel_evaluationName hZF S r horder t htop G hG dτ a b).mp hab
  obtain ⟨y, hay, hcy⟩ := (rel_evaluationName hZF S r horder t htop G hG dτ a c).mp hac
  have hxy : x = y := Subtype.ext ((j).injective (hax.symm.trans hay))
  subst y
  exact hbx.trans hcy.symm

/-- The mixed graph is an actual quotient function on the entire checked
ground domain, including all internally represented indices. -/
theorem evaluation_functionOn {D : M} {τ : Domain E D → Name E S.carrier}
    (dτ : DefinableNames Subtype.val τ) :
    IsFunctionOn EQ (cl (evaluationName hZF t.property dτ)) (j D) := by
  refine ⟨?_, evaluation_functional hZF S r horder t htop G hG dτ, ?_⟩
  · intro z hz
    obtain ⟨x, hzx⟩ := (mem_evaluationName hZF S r horder t htop G hG dτ z).mp hz
    exact ⟨j x.val, ((j).mem_iff x.val D).mpr x.property, cl (τ x),
      (isOrderedPair_iff hQ _ _ _).mpr hzx⟩
  · intro a ha
    obtain ⟨x, hxD, rfl⟩ := (j).members D a ha
    exact ⟨cl (τ ⟨x, hxD⟩),
      (rel_evaluationName hZF S r horder t htop G hG dτ _ _).mpr
        ⟨⟨x, hxD⟩, rfl, rfl⟩⟩

/-- A convenient exact evaluation edge. -/
theorem evaluation_rel {D : M} {τ : Domain E D → Name E S.carrier}
    (dτ : DefinableNames Subtype.val τ) (x : Domain E D) :
    Rel EQ (cl (evaluationName hZF t.property dτ)) (j x.val) (cl (τ x)) :=
  (rel_evaluationName hZF S r horder t htop G hG dτ _ _).mpr ⟨x, rfl, rfl⟩

end Interpretation

end Boffa.InternalNameEvaluation
