import Boffa.InternalChoiceRecursion
import Boffa.InternalRelationOperations

/-!
# Internal Choice and ordinal enumerations

A bounded internal recursion chooses an unused member of a supplied ground
set, using the set itself as a sentinel after exhaustion. A supplied internal
ordinal which does not inject into the set forces exhaustion. The resulting
actual graph gives a bijection from an internal ordinal onto the set.

Every recursion, restriction, inverse graph and ordinal domain is a ground
object. No external well-ordering or externally well-founded membership is
used. The non-injectable ordinal is explicit in this module's construction;
the internal Hartogs theorem discharges it in the final ZFC application.
-/

namespace Boffa.InternalWellOrdering

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalOrdinals InternalChoice
  InternalChoiceRecursion InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

/-- An injective total graph whose output bound is exactly its range. -/
def IsBijection (E : M → M → Prop) (f A B : M) : Prop :=
  IsInjection E f A B ∧ ∀ y : M, E y B → ∃ x : M, Rel E f x y

/-- Slots `[f,A,B]`: the full internal bijection predicate. -/
def bijectionFormula : Formula 3 :=
  injectionFormula.and
    (.all ((Formula.member 0 3).implies (relAt 2 0 1).exists_))

@[simp]
theorem realize_bijectionFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E bijectionFormula env ↔ IsBijection E (env 0) (env 1) (env 2) := by
  simp only [bijectionFormula, realize_and, realize_injectionFormula,
    Realize, realize_exists, realize_relAt, IsBijection]
  rfl

def bijectionAt {n : ℕ} (f A B : Fin n) : Formula n :=
  bijectionFormula.rename (ternaryVars f A B)

@[simp]
theorem realize_bijectionAt (E : M → M → Prop) {n : ℕ}
    (f A B : Fin n) (env : Fin n → M) :
    Realize E (bijectionAt f A B) env ↔ IsBijection E (env f) (env A) (env B) :=
  (realize_rename E bijectionFormula (ternaryVars f A B) env).trans
    (realize_bijectionFormula E (fun i => env (ternaryVars f A B i)))

/-- A fresh value is chosen when one exists; the sentinel A is allowed
only when every actual member of A already occurs in the history. -/
def EnumerationStep (E : M → M → Prop) (g A y : M) : Prop :=
  (E y A ∧ ¬ ∃ j : M, Rel E g j y) ∨
    (y = A ∧ ∀ z : M, E z A → ∃ j : M, Rel E g j z)

/-- Recursion slots `[i,g,y,A]`; the index is read through the history. -/
def enumerationStepFormula : Formula 4 :=
  ((Formula.member 2 3).and ((relAt 2 0 3).exists_).neg).or
    ((Formula.equal 2 3).and
      (.all ((Formula.member 0 4).implies (relAt 3 0 1).exists_)))

@[simp]
theorem realize_enumerationStepFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E enumerationStepFormula env ↔
      EnumerationStep E (env 1) (env 3) (env 2) := by
  simp only [enumerationStepFormula, realize_or, realize_and, Realize,
    realize_neg, realize_exists, realize_relAt, EnumerationStep]
  rfl

theorem enumeration_step_total (hZF : ZFModel E) (g A : M) :
    ∃ y : M, E y (succ hZF A) ∧ EnumerationStep E g A y := by
  classical
  by_cases h : ∃ y : M, E y A ∧ ¬ ∃ j : M, Rel E g j y
  · obtain ⟨y, hy, hfresh⟩ := h
    exact ⟨y, (mem_succ hZF y A).mpr (Or.inl hy), Or.inl ⟨hy, hfresh⟩⟩
  · refine ⟨A, (mem_succ hZF A A).mpr (Or.inr rfl), Or.inr ⟨rfl, ?_⟩⟩
    intro z hz
    by_contra hn
    exact h ⟨z, hz, hn⟩

/-- The complete bounded enumeration is an actual ground graph. -/
theorem exists_enumeration (hZF : ZFModel E) (hAC : Choice E)
    {H : M} (hH : IsOrdinal E H) (A : M) :
    ∃ f : M, IsFunction E f H (succ hZF A) ∧
      ∀ i y : M, E i H → Rel E f i y →
        EnumerationStep E (restrict hZF f i) A y := by
  let params : Fin 1 → M := fun _ => A
  have hstep : ∀ i : M, E i H → ∀ g : M, IsFunction E g i (succ hZF A) →
      ∃ y : M, E y (succ hZF A) ∧
        Realize E enumerationStepFormula (extend i (extend g (extend y params))) := by
    intro i _ g _
    obtain ⟨y, hy, hs⟩ := enumeration_step_total hZF g A
    exact ⟨y, hy, (realize_enumerationStepFormula E _).mpr hs⟩
  obtain ⟨f, hf, hrec⟩ := exists_bounded_choice_recursion hZF hAC hH
    enumerationStepFormula params (succ hZF A) hstep
  exact ⟨f, hf, fun i y hi hiy =>
    (realize_enumerationStepFormula E _).mp (hrec i y hi hiy)⟩

/-- A value belonging to A cannot be the sentinel; hence it was fresh. -/
theorem enumeration_fresh (hZF : ZFModel E) {f H A i y : M}
    (hrec : ∀ i y : M, E i H → Rel E f i y →
      EnumerationStep E (restrict hZF f i) A y)
    (hi : E i H) (hiy : Rel E f i y) (hy : E y A) :
    ∀ j : M, E j i → ¬ Rel E f j y := by
  intro j hji hjy
  rcases hrec i y hi hiy with hnew | hsentinel
  · exact hnew.2 ⟨j, (rel_restrict hZF f i j y).mpr ⟨hjy, hji⟩⟩
  · exact not_mem_self hZF A (hsentinel.1 ▸ hy)

/-- Repetition is impossible among the represented values in A. -/
theorem enumeration_injective_on_values (hZF : ZFModel E) {f H A : M}
    (hH : IsOrdinal E H) (hf : IsFunction E f H (succ hZF A))
    (hrec : ∀ i y : M, E i H → Rel E f i y →
      EnumerationStep E (restrict hZF f i) A y) :
    ∀ i j y : M, Rel E f i y → Rel E f j y → E y A → i = j := by
  intro i j y hiy hjy hy
  have hi := (rel_typed hZF hf.1.1 hiy).1
  have hj := (rel_typed hZF hf.1.1 hjy).1
  rcases hH.2.2 i hi j hj with hij | hij | hji
  · exact False.elim (enumeration_fresh hZF hrec hj hjy hy i hij hiy)
  · exact hij
  · exact False.elim (enumeration_fresh hZF hrec hi hiy hy j hji hjy)

/-- If any member of A were omitted, every stage would select a fresh
member of A, giving an injection of H into A. -/
theorem enumeration_surjective (hZF : ZFModel E) {f H A : M}
    (hH : IsOrdinal E H) (hno : ¬ ∃ e : M, IsInjection E e H A)
    (hf : IsFunction E f H (succ hZF A))
    (hrec : ∀ i y : M, E i H → Rel E f i y →
      EnumerationStep E (restrict hZF f i) A y) :
    ∀ a : M, E a A → ∃ i : M, Rel E f i a := by
  classical
  intro a ha
  by_contra homit
  have hvalues : ∀ i y : M, Rel E f i y → E y A := by
    intro i y hiy
    rcases hrec i y (rel_typed hZF hf.1.1 hiy).1 hiy with hnew | hsentinel
    · exact hnew.1
    · obtain ⟨j, hja⟩ := hsentinel.2 a ha
      exact False.elim (homit ⟨j, ((rel_restrict hZF f i j a).mp hja).1⟩)
  apply hno
  refine ⟨f, ⟨⟨?_, hf.1.2⟩, hf.2⟩, ?_⟩
  · intro z hz
    obtain ⟨i, hi, y, _, hpair⟩ := hf.1.1 z hz
    exact ⟨i, hi, y, hvalues i y ⟨z, hpair, hz⟩, hpair⟩
  · intro i j y hiy hjy
    exact enumeration_injective_on_values hZF hH hf hrec i j y hiy hjy (hvalues i y hiy)

/-- Slots `[i,f,A]`: the enumeration value at i belongs to A. -/
def usedIndexFormula : Formula 3 :=
  ((Formula.member 0 3).and (relAt 2 1 0)).exists_

@[simp]
theorem realize_usedIndexFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E usedIndexFormula env ↔
      ∃ y : M, E y (env 2) ∧ Rel E (env 1) (env 0) y := by
  simp only [usedIndexFormula, realize_exists, realize_and, Realize, realize_relAt]
  rfl

theorem exists_used_domain (hZF : ZFModel E) (f H A : M) :
    ∃ J : M, ∀ i : M, E i J ↔ E i H ∧ ∃ y : M, E y A ∧ Rel E f i y := by
  obtain ⟨J, hJ⟩ := hZF.separation 2 usedIndexFormula (params2 f A) H
  refine ⟨J, ?_⟩
  intro i
  exact (hJ i).trans (and_congr_right (fun _ => realize_usedIndexFormula E _))

/-- The used indices form an initial segment. A prior sentinel would
already have listed every member of A, contradicting the later fresh value. -/
theorem used_domain_transitive (hZF : ZFModel E) {f H A J : M}
    (hH : IsOrdinal E H) (hf : IsFunction E f H (succ hZF A))
    (hrec : ∀ i y : M, E i H → Rel E f i y →
      EnumerationStep E (restrict hZF f i) A y)
    (hJ : ∀ i : M, E i J ↔ E i H ∧ ∃ y : M, E y A ∧ Rel E f i y) :
    Transitive E J := by
  intro i hi j hji
  obtain ⟨hiH, y, hyA, hiy⟩ := (hJ i).mp hi
  have hjH : E j H := hH.1 i hiH j hji
  obtain ⟨z, hjz⟩ := hf.2 j hjH
  apply (hJ j).mpr
  refine ⟨hjH, z, ?_, hjz⟩
  rcases hrec j z hjH hjz with hnew | hsentinel
  · exact hnew.1
  · obtain ⟨k, hky⟩ := hsentinel.2 y hyA
    have hk := (rel_restrict hZF f j k y).mp hky
    have hki : E k i := (isOrdinal_of_mem hH hiH).1 j hji k hk.2
    exact False.elim (enumeration_fresh hZF hrec hiH hiy hyA k hki hk.1)

/-- Restricting the actual enumeration to its used domain yields an
actual bijection onto A. -/
theorem used_restriction_bijection (hZF : ZFModel E) {f H A J : M}
    (hH : IsOrdinal E H) (hno : ¬ ∃ e : M, IsInjection E e H A)
    (hf : IsFunction E f H (succ hZF A))
    (hrec : ∀ i y : M, E i H → Rel E f i y →
      EnumerationStep E (restrict hZF f i) A y)
    (hJ : ∀ i : M, E i J ↔ E i H ∧ ∃ y : M, E y A ∧ Rel E f i y) :
    IsBijection E (restrict hZF f J) J A := by
  have hvalues : ∀ i y : M, Rel E (restrict hZF f J) i y → E y A := by
    intro i y hiy
    have hi := (rel_restrict hZF f J i y).mp hiy
    obtain ⟨_, z, hzA, hiz⟩ := (hJ i).mp hi.2
    exact (hf.1.2 i z y hiz hi.1) ▸ hzA
  have hsub : Subset E J H := fun i hi => ((hJ i).mp hi).1
  have hrfun := restrict_function hZF hf hsub
  refine ⟨⟨⟨⟨?_, hrfun.1.2⟩, hrfun.2⟩, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨i, hi, y, _, hpair⟩ := hrfun.1.1 z hz
    exact ⟨i, hi, y, hvalues i y ⟨z, hpair, hz⟩, hpair⟩
  · intro i j y hiy hjy
    exact enumeration_injective_on_values hZF hH hf hrec i j y
      ((rel_restrict hZF f J i y).mp hiy).1
      ((rel_restrict hZF f J j y).mp hjy).1 (hvalues i y hiy)
  · intro a ha
    obtain ⟨i, hia⟩ := enumeration_surjective hZF hH hno hf hrec a ha
    have hiH := (rel_typed hZF hf.1.1 hia).1
    exact ⟨i, (rel_restrict hZF f J i a).mpr
      ⟨hia, (hJ i).mpr ⟨hiH, a, ha, hia⟩⟩⟩

/-- Slots `[y,x,f]`: reverse the supplied graph's argument order. -/
def inverseFormula : Formula 3 := relAt 2 1 0

@[simp]
theorem realize_inverseFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E inverseFormula env ↔ Rel E (env 2) (env 1) (env 0) :=
  realize_relAt E 2 1 0 env

noncomputable def inverse (hZF : ZFModel E) (f A B : M) : M :=
  graph hZF inverseFormula (fun _ : Fin 1 => f) B A

theorem rel_inverse (hZF : ZFModel E) {f A B : M}
    (hf : IsRelation E f A B) (y x : M) :
    Rel E (inverse hZF f A B) y x ↔ Rel E f x y := by
  rw [inverse, rel_graph, realize_inverseFormula]
  constructor
  · exact fun h => h.2.2
  · intro hxy
    have ht := rel_typed hZF hf hxy
    exact ⟨ht.2, ht.1, hxy⟩

theorem inverse_bijection (hZF : ZFModel E) {f A B : M}
    (hf : IsBijection E f A B) : IsBijection E (inverse hZF f A B) B A := by
  have hr := hf.1.1.1.1
  refine ⟨⟨⟨⟨graph_relation hZF inverseFormula (fun _ : Fin 1 => f) B A, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro y x z hyx hyz
    exact hf.1.2 x z y ((rel_inverse hZF hr y x).mp hyx)
      ((rel_inverse hZF hr y z).mp hyz)
  · intro y hy
    obtain ⟨x, hxy⟩ := hf.2 y hy
    exact ⟨x, (rel_inverse hZF hr y x).mpr hxy⟩
  · intro y z x hyx hzx
    exact hf.1.1.1.2 x y z ((rel_inverse hZF hr y x).mp hyx)
      ((rel_inverse hZF hr z x).mp hzx)
  · intro x hx
    obtain ⟨y, hxy⟩ := hf.1.1.2 x hx
    exact ⟨y, (rel_inverse hZF hr y x).mpr hxy⟩

/-- Choice plus one internal Hartogs witness gives an actual ordinal
bijection. All representations are constructed inside the ground model. -/
theorem exists_ordinal_bijection_of_bound (hZF : ZFModel E) (hAC : Choice E)
    (A : M) {H : M} (hH : IsOrdinal E H)
    (hno : ¬ ∃ e : M, IsInjection E e H A) :
    ∃ J f : M, IsOrdinal E J ∧ Subset E J H ∧ IsBijection E f J A := by
  obtain ⟨f, hf, hrec⟩ := exists_enumeration hZF hAC hH A
  obtain ⟨J, hJ⟩ := exists_used_domain hZF f H A
  have hsub : Subset E J H := fun i hi => ((hJ i).mp hi).1
  have htrans := used_domain_transitive hZF hH hf hrec hJ
  exact ⟨J, restrict hZF f J,
    InternalCompatibleUnions.ordinal_of_transitive_subset hH hsub htrans,
    hsub, used_restriction_bijection hZF hH hno hf hrec hJ⟩

theorem exists_ordinal_injection_of_bound (hZF : ZFModel E) (hAC : Choice E)
    (A : M) {H : M} (hH : IsOrdinal E H)
    (hno : ¬ ∃ e : M, IsInjection E e H A) :
    ∃ J e : M, IsOrdinal E J ∧ IsInjection E e A J := by
  obtain ⟨J, f, hJ, _, hf⟩ := exists_ordinal_bijection_of_bound hZF hAC A hH hno
  exact ⟨J, inverse hZF f J A, hJ, (inverse_bijection hZF hf).1⟩

end Boffa.InternalWellOrdering
