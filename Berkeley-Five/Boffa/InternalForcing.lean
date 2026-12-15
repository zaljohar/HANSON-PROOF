import Boffa.InternalFunctions
import Boffa.GroundPoset

/-!
# The actual internally bounded partial-function condition set

The condition carrier is constructed inside the supplied ZF structure by
Separation from its set of all partial-function graphs. A graph is admitted
exactly when its internal domain injects into some member of the supplied
bound κ. For an internal cardinal κ, this is the intended small-domain
criterion; no external cardinal bound is inferred here.

The stronger-condition order is actual reverse inclusion of internal graphs.
Its first-order definition and condition-domain definition are constructed,
and an actual ground-generic filter exists through the empty condition when
the ground carrier is externally countable and κ has a member.

This constructs the represented poset instead of supplying it as a field.
It does not establish regular-cardinal closure or construct the full set-name
hierarchy of a forcing extension.
-/

namespace Boffa.InternalForcing

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Fixed parameters for the actual condition formula. -/
def parameters (A B κ : M) : Fin 3 → M :=
  extend A (extend B (extend κ Fin.elim0))

/-- The internal set of small partial-function graphs is obtained by actual
Separation. Both its graph and its injection witnesses are ground objects. -/
theorem exists_conditions (hZF : ZFModel E) (A B κ : M) :
    ∃ P : M, ∀ f : M, E f P ↔ IsSmallPartialFunction E f A B κ := by
  obtain ⟨P, hP⟩ := hZF.separation 3 smallPartialFunctionFormula
    (parameters A B κ) (allPartialFunctions hZF A B)
  refine ⟨P, ?_⟩
  intro f
  rw [hP f, realize_smallPartialFunctionFormula]
  change (E f (allPartialFunctions hZF A B) ∧ IsSmallPartialFunction E f A B κ) ↔ _
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨(mem_allPartialFunctions hZF f A B).mpr h.1, h⟩

noncomputable def conditions (hZF : ZFModel E) (A B κ : M) : M :=
  Classical.choose (exists_conditions hZF A B κ)

theorem mem_conditions (hZF : ZFModel E) (f A B κ : M) :
    E f (conditions hZF A B κ) ↔ IsSmallPartialFunction E f A B κ :=
  Classical.choose_spec (exists_conditions hZF A B κ) f

/-- The represented forcing poset uses actual graph inclusion. -/
noncomputable def poset (hZF : ZFModel E) (A B κ : M) : GroundPoset.Poset E where
  carrier := conditions hZF A B κ
  below p q := Subset E q p
  refl := by
    intro p _ x hx
    exact hx
  trans := by
    intro p q r _ _ _ hpq hqr x hx
    exact hpq x (hqr x hx)

abbrev Condition (hZF : ZFModel E) (A B κ : M) :=
  GroundPoset.Condition (poset hZF A B κ)

theorem condition_small (hZF : ZFModel E) {A B κ : M}
    (p : Condition hZF A B κ) : IsSmallPartialFunction E p.val A B κ :=
  (mem_conditions hZF p.val A B κ).mp p.property

theorem condition_partial (hZF : ZFModel E) {A B κ : M}
    (p : Condition hZF A B κ) : IsPartialFunction E p.val A B :=
  (condition_small hZF p).1

theorem le_iff_subset (hZF : ZFModel E) {A B κ : M}
    (p q : Condition hZF A B κ) : p ≤ q ↔ Subset E q.val p.val := Iff.rfl

/-- Reverse graph inclusion really is antisymmetric on the represented
conditions, by the ground structure's Extensionality axiom. -/
theorem condition_antisymm (hZF : ZFModel E) {A B κ : M}
    {p q : Condition hZF A B κ} (hpq : p ≤ q) (hqp : q ≤ p) : p = q := by
  apply Subtype.ext
  apply hZF.extensionality
  intro x
  exact ⟨hqp x, hpq x⟩

/-- Stronger conditions preserve all previously assigned pairs. -/
theorem rel_of_le (hZF : ZFModel E) {A B κ : M}
    {p q : Condition hZF A B κ} (hqp : q ≤ p) {x y : M}
    (hxy : Rel E p.val x y) : Rel E q.val x y := by
  obtain ⟨z, hpair, hz⟩ := hxy
  exact ⟨z, hpair, hqp z hz⟩

/-- The condition-domain formula is exactly the constructed carrier,
including all its internally coded injection witnesses. -/
theorem condition_formula_iff (hZF : ZFModel E) (A B κ x : M) :
    Realize E smallPartialFunctionFormula (extend x (parameters A B κ)) ↔
      ∃ p : Condition hZF A B κ, p.val = x := by
  rw [realize_smallPartialFunctionFormula]
  change IsSmallPartialFunction E x A B κ ↔ _
  constructor
  · intro hx
    exact ⟨⟨x, (mem_conditions hZF x A B κ).mpr hx⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact condition_small hZF p

/-- Slots `[stronger,weaker,A,B,κ]`: the weaker graph is included in the
stronger graph. The extra parameters are retained for the forcing compiler. -/
def orderFormula : Formula 5 :=
  subsetFormula.rename (binaryVars 1 0)

theorem order_formula_iff (hZF : ZFModel E) {A B κ : M}
    (q p : Condition hZF A B κ) :
    Realize E orderFormula (extend q.val (extend p.val (parameters A B κ))) ↔ q ≤ p := by
  rfl

/-- The empty graph is small as soon as the bound has one member. Its domain
and injection are the actual ground empty set; no cardinal choice is used. -/
theorem empty_small (hZF : ZFModel E) (A B κ : M) (hκ : ∃ β : M, E β κ) :
    IsSmallPartialFunction E (empty hZF) A B κ := by
  obtain ⟨β, hβ⟩ := hκ
  exact ⟨isPartialFunction_empty hZF A B, empty hZF, isDomain_empty hZF,
    β, hβ, empty hZF, isInjection_empty hZF β⟩

noncomputable def emptyCondition (hZF : ZFModel E) (A B κ : M)
    (hκ : ∃ β : M, E β κ) : Condition hZF A B κ :=
  ⟨empty hZF, (mem_conditions hZF _ A B κ).mpr (empty_small hZF A B κ hκ)⟩

theorem le_emptyCondition (hZF : ZFModel E) {A B κ : M}
    (hκ : ∃ β : M, E β κ) (p : Condition hZF A B κ) :
    p ≤ emptyCondition hZF A B κ hκ := by
  intro x hx
  exact False.elim (mem_empty hZF x hx)

/-- The actual constructed internal poset has a ground-generic filter.
Only the ground model is assumed externally countable; no ambient partial
function space or external closure is substituted for its condition set. -/
theorem exists_ground_generic [Countable M] (hZF : ZFModel E) (A B κ : M)
    (hκ : ∃ β : M, E β κ) :
    ∃ G : Set (Condition hZF A B κ), GroundPoset.Generic (poset hZF A B κ) G ∧
      emptyCondition hZF A B κ hκ ∈ G :=
  GroundPoset.exists_generic (poset hZF A B κ) (emptyCondition hZF A B κ hκ)

end Boffa.InternalForcing
