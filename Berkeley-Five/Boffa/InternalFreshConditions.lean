import Boffa.InternalForcing
import Boffa.InternalFunctionUpdates

/-!
# Fresh extensions of the actual internal forcing conditions

A condition is an actual ground-model function graph whose internal domain
injects into some member of the bound κ. Extending its domain by one point
is proved to preserve this condition property when κ is internally closed
under successor. The new graph, domain, and witnessing injection are all
constructed ground objects; no closure principle is supplied as a field.

Infinity proves that some nonempty successor-closed bound exists in every
ZF structure. This does not identify that bound with the manuscript's
successor cardinal, or prove the required internal chain-closure theorem.
The arguments allow externally ill-founded and omega-nonstandard models.
-/

namespace Boffa.InternalFreshConditions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalForcing

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Closure of the ground bound under its own set-theoretic successor. -/
def SuccessorClosed (hZF : ZFModel E) (κ : M) : Prop :=
  ∀ β : M, E β κ → E (succ hZF β) κ

/-- The injection witnessing smallness can itself be extended: send the
new input a to β, outside β by Foundation, and enlarge the target to β+1.
All three updated sets are internal objects of the supplied model. -/
theorem small_update (hZF : ZFModel E) {A B κ f a b : M}
    (hκ : SuccessorClosed hZF κ) (hf : IsSmallPartialFunction E f A B κ)
    (ha : E a A) (hb : E b B) (hfresh : ¬ ∃ y : M, Rel E f a y) :
    IsSmallPartialFunction E (update hZF f a b) A B κ := by
  obtain ⟨hpartial, d, hd, β, hβ, e, he⟩ := hf
  have had : ¬ E a d := fun h => hfresh ((hd a).mp h)
  refine ⟨partialFunction_update hZF hpartial ha hb hfresh,
    insert hZF a d, isDomain_update hZF hd a b,
    succ hZF β, hκ β hβ, update hZF e a β, ?_⟩
  exact injection_update hZF he had (not_mem_self hZF β)

/-- The actual stronger condition obtained by assigning a fresh input. -/
noncomputable def freshExtension (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (p : Condition hZF A B κ)
    (a : M) (ha : E a A) (b : M) (hb : E b B)
    (hfresh : ¬ ∃ y : M, Rel E p.val a y) : Condition hZF A B κ :=
  ⟨update hZF p.val a b, (mem_conditions hZF _ A B κ).mpr
    (small_update hZF hκ (condition_small hZF p) ha hb hfresh)⟩

theorem freshExtension_le (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (p : Condition hZF A B κ)
    (a : M) (ha : E a A) (b : M) (hb : E b B)
    (hfresh : ¬ ∃ y : M, Rel E p.val a y) :
    freshExtension hZF hκ p a ha b hb hfresh ≤ p :=
  update_extends hZF p.val a b

theorem rel_freshExtension (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (p : Condition hZF A B κ)
    (a : M) (ha : E a A) (b : M) (hb : E b B)
    (hfresh : ¬ ∃ y : M, Rel E p.val a y) (x y : M) :
    Rel E (freshExtension hZF hκ p a ha b hb hfresh).val x y ↔
      Rel E p.val x y ∨ (x = a ∧ y = b) :=
  rel_update hZF p.val a b x y

theorem rel_freshExtension_at (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (p : Condition hZF A B κ)
    (a : M) (ha : E a A) (b : M) (hb : E b B)
    (hfresh : ¬ ∃ y : M, Rel E p.val a y) :
    Rel E (freshExtension hZF hκ p a ha b hb hfresh).val a b :=
  rel_update_at hZF p.val a b

/-- Every condition can be strengthened to assign any specified input,
provided the target has a member. This conclusion uses the constructed
fresh extension, not an assumed extension-density property. -/
theorem exists_extension_assigning (hZF : ZFModel E) {A B κ : M}
    (hκ : SuccessorClosed hZF κ) (p : Condition hZF A B κ)
    (a : M) (ha : E a A) (hB : ∃ b : M, E b B) :
    ∃ q : Condition hZF A B κ, q ≤ p ∧ ∃ b : M, Rel E q.val a b := by
  classical
  by_cases h : ∃ b : M, Rel E p.val a b
  · exact ⟨p, le_rfl, h⟩
  · obtain ⟨b, hb⟩ := hB
    exact ⟨freshExtension hZF hκ p a ha b hb h,
      freshExtension_le hZF hκ p a ha b hb h,
      b, rel_freshExtension_at hZF hκ p a ha b hb h⟩

/-- Infinity supplies an actual nonempty successor-closed bound. This is
an existence result for a bound, not a cardinal-identification theorem. -/
theorem exists_successorClosed_bound (hZF : ZFModel E) :
    ∃ κ : M, E (empty hZF) κ ∧ SuccessorClosed hZF κ := by
  obtain ⟨κ, e, he, heκ, hsucc⟩ := hZF.infinity
  have heq : e = empty hZF := empty_unique hZF he
  refine ⟨κ, heq ▸ heκ, ?_⟩
  intro β hβ
  obtain ⟨s, hs, hsκ⟩ := hsucc β hβ
  have hseq : s = succ hZF β := by
    apply hZF.extensionality
    intro x
    exact (hs x).trans (mem_succ hZF x β).symm
  exact hseq ▸ hsκ

/-- A single internal bound supports an empty condition and all the
fresh-assignment density results above, without a further model axiom. -/
theorem exists_bound_and_emptyCondition (hZF : ZFModel E) (A B : M) :
    ∃ κ : M, SuccessorClosed hZF κ ∧ Nonempty (Condition hZF A B κ) := by
  obtain ⟨κ, hzero, hκ⟩ := exists_successorClosed_bound hZF
  exact ⟨κ, hκ, ⟨emptyCondition hZF A B κ ⟨empty hZF, hzero⟩⟩⟩

end Boffa.InternalFreshConditions
