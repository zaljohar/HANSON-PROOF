import Boffa.InternalFreshConditions

/-!
# The total function determined by an actual ground-generic filter

Conditions here are the constructed, internally small ground function
graphs. Their union relation is functional by directedness. To prove
totality, the coordinate-assignment predicate is expressed by a concrete
pure-membership formula; Separation codes it as a ground dense set. The
fresh-extension theorem supplies density. Ground genericity then supplies
an assignment at every member of the internal input set.

The resulting function is external semantic data extracted from G. Its
graph is not claimed to be an object of the ground model, nor is a full
set-forcing extension or preservation theorem asserted.
-/

namespace Boffa.InternalGenericFunction

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalForcing InternalFreshConditions

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The graph union of the ground conditions in G, as a semantic relation. -/
def UnionRel (hZF : ZFModel E) {A B κ : M}
    (G : Set (Condition hZF A B κ)) (a b : M) : Prop :=
  ∃ p ∈ G, Rel E p.val a b

theorem unionRel_typed (hZF : ZFModel E) {A B κ a b : M}
    {G : Set (Condition hZF A B κ)} (h : UnionRel hZF G a b) : E a A ∧ E b B := by
  obtain ⟨p, _, hp⟩ := h
  exact rel_typed hZF (condition_partial hZF p).1 hp

/-- Directedness combines two graph witnesses inside one actual stronger
condition, whose function property forces their outputs to agree. -/
theorem unionRel_functional (hZF : ZFModel E) {A B κ a b c : M}
    {G : Set (Condition hZF A B κ)} (hG : GroundPoset.Generic (poset hZF A B κ) G)
    (hab : UnionRel hZF G a b) (hac : UnionRel hZF G a c) : b = c := by
  obtain ⟨p, hpG, hp⟩ := hab
  obtain ⟨q, hqG, hq⟩ := hac
  obtain ⟨r, _, hrp, hrq⟩ := hG.filter.directed p hpG q hqG
  exact (condition_partial hZF r).2 a b c
    (rel_of_le hZF hrp hp) (rel_of_le hZF hrq hq)

/-- Slots `[p,a]`: the actual graph p assigns some output to a. -/
def assignedFormula : Formula 2 := domainMemberFormula.rename (binaryVars 1 0)

theorem realize_assignedFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E assignedFormula env ↔ ∃ b : M, Rel E (env 0) (env 1) b := by
  simp only [assignedFormula, realize_rename, realize_domainMemberFormula]
  rfl

/-- Each coordinate is assigned in every ground generic. The dense-set
code is constructed by Separation from the displayed formula. -/
theorem unionRel_total (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (hB : ∃ b : M, E b B)
    {G : Set (Condition hZF A B κ)} (hG : GroundPoset.Generic (poset hZF A B κ) G)
    (a : M) (ha : E a A) : ∃ b : M, UnionRel hZF G a b := by
  let d : Condition hZF A B κ → Prop := fun p => ∃ b : M, Rel E p.val a b
  have hdef : ∀ p : Condition hZF A B κ,
      d p ↔ Realize E assignedFormula (extend p.val (extend a Fin.elim0)) := by
    intro p
    rw [realize_assignedFormula]
    rfl
  have hdense : ForcingSemantics.Dense d := by
    intro p
    exact exists_extension_assigning hZF hκ p a ha hB
  obtain ⟨p, hpG, b, hb⟩ := hG.meets_definable hZF assignedFormula
    (extend a Fin.elim0) d hdef hdense
  exact ⟨b, p, hpG, hb⟩

/-- The total map induced by G has the exact internal input and output
extensions as its domain and codomain. It is not a claimed ground object. -/
noncomputable def value (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (hB : ∃ b : M, E b B)
    {G : Set (Condition hZF A B κ)} (hG : GroundPoset.Generic (poset hZF A B κ) G)
    (a : {x : M // E x A}) : {y : M // E y B} :=
  ⟨Classical.choose (unionRel_total hZF hκ hB hG a.val a.property),
    (unionRel_typed hZF
      (Classical.choose_spec (unionRel_total hZF hκ hB hG a.val a.property))).2⟩

theorem unionRel_value (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (hB : ∃ b : M, E b B)
    {G : Set (Condition hZF A B κ)} (hG : GroundPoset.Generic (poset hZF A B κ) G)
    (a : {x : M // E x A}) :
    UnionRel hZF G a.val (value hZF hκ hB hG a).val :=
  Classical.choose_spec (unionRel_total hZF hκ hB hG a.val a.property)

theorem unionRel_iff_value (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (hB : ∃ b : M, E b B)
    {G : Set (Condition hZF A B κ)} (hG : GroundPoset.Generic (poset hZF A B κ) G)
    (a : {x : M // E x A}) (b : M) :
    UnionRel hZF G a.val b ↔ (value hZF hκ hB hG a).val = b := by
  constructor
  · exact fun hb => unionRel_functional hZF hG (unionRel_value hZF hκ hB hG a) hb
  · intro h
    exact h ▸ unionRel_value hZF hκ hB hG a

/-- Every condition in G is extended by the extracted total function. -/
theorem value_extends_condition (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (hB : ∃ b : M, E b B)
    {G : Set (Condition hZF A B κ)} (hG : GroundPoset.Generic (poset hZF A B κ) G)
    {p : Condition hZF A B κ} (hp : p ∈ G)
    (a : {x : M // E x A}) (b : M) (hab : Rel E p.val a.val b) :
    (value hZF hκ hB hG a).val = b :=
  (unionRel_iff_value hZF hκ hB hG a b).mp ⟨p, hp, hab⟩

/-- With the displayed internal bound, a ground generic and its total
function are constructed from external countability and the ZF axioms. -/
theorem exists_generic_function [Countable M] (hZF : ZFModel E) (A B κ : M)
    (hκ : SuccessorClosed hZF κ) (hκmem : ∃ β : M, E β κ)
    (hB : ∃ b : M, E b B) :
    ∃ G : Set (Condition hZF A B κ), GroundPoset.Generic (poset hZF A B κ) G ∧
      ∃ f : {x : M // E x A} → {y : M // E y B},
        ∀ a b, UnionRel hZF G a.val b ↔ (f a).val = b := by
  obtain ⟨G, hG, _⟩ := exists_ground_generic hZF A B κ hκmem
  exact ⟨G, hG, value hZF hκ hB hG, unionRel_iff_value hZF hκ hB hG⟩

/-- Infinity supplies a suitable bound for a concrete instance. No
additional closure axiom is used for this existential conclusion. -/
theorem exists_bound_generic_function [Countable M] (hZF : ZFModel E) (A B : M)
    (hB : ∃ b : M, E b B) :
    ∃ κ : M, SuccessorClosed hZF κ ∧
      ∃ G : Set (Condition hZF A B κ), GroundPoset.Generic (poset hZF A B κ) G ∧
        ∃ f : {x : M // E x A} → {y : M // E y B},
          ∀ a b, UnionRel hZF G a.val b ↔ (f a).val = b := by
  obtain ⟨κ, hzero, hκ⟩ := exists_successorClosed_bound hZF
  exact ⟨κ, hκ, exists_generic_function hZF A B κ hκ ⟨empty hZF, hzero⟩ hB⟩

end Boffa.InternalGenericFunction
