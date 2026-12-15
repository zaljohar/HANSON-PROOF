import Boffa.InternalFunctionUpdates
import Boffa.InternalOrdinals

/-!
# Actual restrictions of internal function graphs

Restriction is obtained by Separation from the supplied ground graph. Its
formula refers only to membership and the internal ordered-pair predicate.
The restriction object, its domain, and every update used below are objects
of the same arbitrary ground model. No external sequence or recursion is
converted into a ground set.
-/

namespace Boffa.InternalFunctionRestrictions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Raw membership specification of graph restriction. -/
def IsRestriction (E : M → M → Prop) (r f A : M) : Prop :=
  ∀ z : M, E z r ↔ E z f ∧ ∃ x : M, E x A ∧ ∃ y : M, IsOrderedPair E z x y

/-- Slots `[z,A]`: z is an ordered pair whose first coordinate belongs to A. -/
def restrictionMemberFormula : Formula 2 :=
  ((Formula.member 0 2).and (orderedPairAt 2 1 0).exists_).exists_

@[simp]
theorem realize_restrictionMemberFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E restrictionMemberFormula env ↔
      ∃ x : M, E x (env 1) ∧ ∃ y : M, IsOrderedPair E (env 0) x y := by
  simp only [restrictionMemberFormula, realize_exists, realize_and,
    realize_orderedPairAt, Realize]
  rfl

/-- Slots `[r,f,A]`: r is exactly f restricted to first coordinates in A. -/
def restrictionFormula : Formula 3 :=
  .all ((Formula.member 0 1).iff
    ((Formula.member 0 2).and
      (restrictionMemberFormula.rename (binaryVars 0 3))))

@[simp]
theorem realize_restrictionFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E restrictionFormula env ↔
      IsRestriction E (env 0) (env 1) (env 2) := by
  simp only [restrictionFormula, Realize, realize_iff, realize_and, realize_rename,
    realize_restrictionMemberFormula, IsRestriction]
  rfl

def restrictionAt {n : ℕ} (r f A : Fin n) : Formula n :=
  restrictionFormula.rename (ternaryVars r f A)

@[simp]
theorem realize_restrictionAt (E : M → M → Prop) {n : ℕ}
    (r f A : Fin n) (env : Fin n → M) :
    Realize E (restrictionAt r f A) env ↔
      IsRestriction E (env r) (env f) (env A) :=
  (realize_rename E restrictionFormula (ternaryVars r f A) env).trans
    (realize_restrictionFormula E (fun i => env (ternaryVars r f A i)))

theorem exists_restriction (hZF : ZFModel E) (f A : M) :
    ∃ r : M, IsRestriction E r f A := by
  obtain ⟨r, hr⟩ := hZF.separation 1 restrictionMemberFormula
    (fun _ : Fin 1 => A) f
  refine ⟨r, ?_⟩
  intro z
  exact (hr z).trans (and_congr_right
    (fun _ => realize_restrictionMemberFormula E (extend z (fun _ => A))))

noncomputable def restrict (hZF : ZFModel E) (f A : M) : M :=
  Classical.choose (exists_restriction hZF f A)

theorem isRestriction_restrict (hZF : ZFModel E) (f A : M) :
    IsRestriction E (restrict hZF f A) f A :=
  Classical.choose_spec (exists_restriction hZF f A)

theorem mem_restrict (hZF : ZFModel E) (z f A : M) :
    E z (restrict hZF f A) ↔
      E z f ∧ ∃ x : M, E x A ∧ ∃ y : M, IsOrderedPair E z x y :=
  isRestriction_restrict hZF f A z

theorem restriction_unique (hZF : ZFModel E) {r s f A : M}
    (hr : IsRestriction E r f A) (hs : IsRestriction E s f A) : r = s := by
  apply hZF.extensionality
  intro z
  exact (hr z).trans (hs z).symm

theorem isRestriction_iff_eq (hZF : ZFModel E) (r f A : M) :
    IsRestriction E r f A ↔ r = restrict hZF f A := by
  constructor
  · intro hr
    exact restriction_unique hZF hr (isRestriction_restrict hZF f A)
  · intro hr
    subst r
    exact isRestriction_restrict hZF f A

theorem restriction_subset {r f A : M} (hr : IsRestriction E r f A) :
    Subset E r f := fun z hz => ((hr z).mp hz).1

theorem restrict_subset (hZF : ZFModel E) (f A : M) :
    Subset E (restrict hZF f A) f :=
  restriction_subset (isRestriction_restrict hZF f A)

/-- The exact relation law needs no well-typedness assumption on f. -/
theorem rel_of_isRestriction (hZF : ZFModel E) {r f A : M}
    (hr : IsRestriction E r f A) (x y : M) :
    Rel E r x y ↔ Rel E f x y ∧ E x A := by
  constructor
  · rintro ⟨z, hzxy, hzr⟩
    obtain ⟨hzf, a, ha, b, hzab⟩ := (hr z).mp hzr
    have heq : orderedPair hZF x y = orderedPair hZF a b :=
      ((isOrderedPair_iff hZF z x y).mp hzxy).symm.trans
        ((isOrderedPair_iff hZF z a b).mp hzab)
    obtain ⟨hxa, _⟩ := (orderedPair_eq_iff hZF x y a b).mp heq
    exact ⟨⟨z, hzxy, hzf⟩, hxa.symm ▸ ha⟩
  · rintro ⟨⟨z, hzxy, hzf⟩, hx⟩
    exact ⟨z, hzxy, (hr z).mpr ⟨hzf, x, hx, y, hzxy⟩⟩

@[simp]
theorem rel_restrict (hZF : ZFModel E) (f A x y : M) :
    Rel E (restrict hZF f A) x y ↔ Rel E f x y ∧ E x A :=
  rel_of_isRestriction hZF (isRestriction_restrict hZF f A) x y

theorem restriction_relation (hZF : ZFModel E) {r f A D B : M}
    (hr : IsRestriction E r f A) (hf : IsRelation E f D B) :
    IsRelation E r A B := by
  intro z hz
  obtain ⟨hzf, x, hx, y, hp⟩ := (hr z).mp hz
  exact ⟨x, hx, y, (rel_typed hZF hf ⟨z, hp, hzf⟩).2, hp⟩

theorem restrict_relation (hZF : ZFModel E) {f A D B : M}
    (hf : IsRelation E f D B) : IsRelation E (restrict hZF f A) A B :=
  restriction_relation hZF (isRestriction_restrict hZF f A) hf

theorem restriction_partialFunction (hZF : ZFModel E) {r f A D B : M}
    (hr : IsRestriction E r f A) (hf : IsPartialFunction E f D B) :
    IsPartialFunction E r A B := by
  refine ⟨restriction_relation hZF hr hf.1, ?_⟩
  intro x y z hxy hxz
  exact hf.2 x y z ((rel_of_isRestriction hZF hr x y).mp hxy).1
    ((rel_of_isRestriction hZF hr x z).mp hxz).1

theorem restrict_partialFunction (hZF : ZFModel E) {f A D B : M}
    (hf : IsPartialFunction E f D B) :
    IsPartialFunction E (restrict hZF f A) A B :=
  restriction_partialFunction hZF (isRestriction_restrict hZF f A) hf

theorem restriction_function (hZF : ZFModel E) {r f A D B : M}
    (hr : IsRestriction E r f A) (hf : IsFunction E f D B) (hA : Subset E A D) :
    IsFunction E r A B := by
  refine ⟨restriction_partialFunction hZF hr hf.1, ?_⟩
  intro x hx
  obtain ⟨y, hxy⟩ := hf.2 x (hA x hx)
  exact ⟨y, (rel_of_isRestriction hZF hr x y).mpr ⟨hxy, hx⟩⟩

theorem restrict_function (hZF : ZFModel E) {f A D B : M}
    (hf : IsFunction E f D B) (hA : Subset E A D) :
    IsFunction E (restrict hZF f A) A B :=
  restriction_function hZF (isRestriction_restrict hZF f A) hf hA

/-- Restricting a graph to any input bound containing its full domain
leaves that actual graph unchanged. -/
theorem restrict_eq_self_of_bound (hZF : ZFModel E) {f A D B : M}
    (hf : IsRelation E f D B) (hDA : Subset E D A) : restrict hZF f A = f := by
  apply hZF.extensionality
  intro z
  constructor
  · exact restrict_subset hZF f A z
  · intro hz
    obtain ⟨x, hx, y, _, hp⟩ := hf z hz
    exact (mem_restrict hZF z f A).mpr ⟨hz, x, hDA x hx, y, hp⟩

theorem restrict_eq_self (hZF : ZFModel E) {f D B : M}
    (hf : IsRelation E f D B) : restrict hZF f D = f :=
  restrict_eq_self_of_bound hZF hf (fun _ hx => hx)

/-- Nested restrictions to a smaller input set coincide. This holds even
when the starting object contains elements other than ordered pairs. -/
theorem restrict_restrict_of_subset (hZF : ZFModel E) {f A C : M}
    (hAC : Subset E A C) :
    restrict hZF (restrict hZF f C) A = restrict hZF f A := by
  apply hZF.extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨hzC, hx⟩ := (mem_restrict hZF z (restrict hZF f C) A).mp hz
    exact (mem_restrict hZF z f A).mpr ⟨((mem_restrict hZF z f C).mp hzC).1, hx⟩
  · intro hz
    obtain ⟨hzf, x, hx, y, hp⟩ := (mem_restrict hZF z f A).mp hz
    exact (mem_restrict hZF z (restrict hZF f C) A).mpr
      ⟨(mem_restrict hZF z f C).mpr ⟨hzf, x, hAC x hx, y, hp⟩,
        x, hx, y, hp⟩

theorem restrict_eq_of_agree (hZF : ZFModel E) {f g A D B C F : M}
    (hf : IsRelation E f D B) (hg : IsRelation E g C F)
    (hagree : ∀ x y : M, E x A → (Rel E f x y ↔ Rel E g x y)) :
    restrict hZF f A = restrict hZF g A := by
  apply graph_ext hZF (restrict_relation hZF hf) (restrict_relation hZF hg)
  intro x y
  rw [rel_restrict hZF, rel_restrict hZF]
  constructor
  · rintro ⟨hxy, hx⟩
    exact ⟨(hagree x y hx).mp hxy, hx⟩
  · rintro ⟨hxy, hx⟩
    exact ⟨(hagree x y hx).mpr hxy, hx⟩

/-- A partial function extending a total graph has exactly that graph as
its restriction to the old domain. -/
theorem restrict_eq_of_extension (hZF : ZFModel E) {f g A B D C : M}
    (hf : IsFunction E f A B) (hg : IsPartialFunction E g D C)
    (hfg : Subset E f g) : restrict hZF g A = f := by
  apply graph_ext hZF (restrict_relation hZF hg.1) hf.1.1
  intro x y
  rw [rel_restrict hZF]
  constructor
  · rintro ⟨hgxy, hx⟩
    obtain ⟨z, hfxz⟩ := hf.2 x hx
    have hyz := hg.2 x y z hgxy (rel_mono hfg hfxz)
    exact hyz.symm ▸ hfxz
  · intro hxy
    exact ⟨rel_mono hfg hxy, (rel_typed hZF hf.1.1 hxy).1⟩

theorem restrict_empty (hZF : ZFModel E) (A : M) :
    restrict hZF (empty hZF) A = empty hZF := by
  apply hZF.extensionality
  intro z
  constructor
  · intro hz
    exact (restrict_subset hZF (empty hZF) A z hz)
  · intro hz
    exact False.elim (mem_empty hZF z hz)

theorem restrict_to_empty (hZF : ZFModel E) (f : M) :
    restrict hZF f (empty hZF) = empty hZF := by
  apply hZF.extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨_, x, hx, _⟩ := (mem_restrict hZF z f (empty hZF)).mp hz
    exact False.elim (mem_empty hZF x hx)
  · intro hz
    exact False.elim (mem_empty hZF z hz)

/-- An update at an input outside the restriction set does not change
the restriction. This statement also allows untyped starting graphs. -/
theorem restrict_update_of_not_mem (hZF : ZFModel E) (f a b A : M)
    (ha : ¬ E a A) :
    restrict hZF (update hZF f a b) A = restrict hZF f A := by
  apply hZF.extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨hzup, x, hx, y, hp⟩ := (mem_restrict hZF z (update hZF f a b) A).mp hz
    rcases (mem_update hZF z f a b).mp hzup with hzold | hznew
    · exact (mem_restrict hZF z f A).mpr ⟨hzold, x, hx, y, hp⟩
    · have heq : orderedPair hZF x y = orderedPair hZF a b :=
        ((isOrderedPair_iff hZF z x y).mp hp).symm.trans hznew
      have hxa := ((orderedPair_eq_iff hZF x y a b).mp heq).1
      exact False.elim (ha (hxa ▸ hx))
  · intro hz
    obtain ⟨hzf, x, hx, y, hp⟩ := (mem_restrict hZF z f A).mp hz
    exact (mem_restrict hZF z (update hZF f a b) A).mpr
      ⟨update_extends hZF f a b z hzf, x, hx, y, hp⟩

/-- Appending one new value at the old domain ordinal gives an actual
function on its successor. Foundation proves freshness of the new input. -/
theorem function_update_on_succ (hZF : ZFModel E) {f d B b : M}
    (hf : IsFunction E f d B) (hb : E b B) :
    IsFunction E (update hZF f d b) (succ hZF d) B := by
  have hdsub : Subset E d (succ hZF d) :=
    fun x hx => (mem_succ hZF x d).mpr (Or.inl hx)
  have hpartial := partialFunction_mono hf.1 hdsub (fun _ hx => hx)
  have hfresh : ¬ ∃ y : M, Rel E f d y := by
    rintro ⟨y, hdy⟩
    exact not_mem_self hZF d (rel_typed hZF hf.1.1 hdy).1
  refine ⟨partialFunction_update hZF hpartial
    ((mem_succ hZF d d).mpr (Or.inr rfl)) hb hfresh, ?_⟩
  intro x hx
  rcases (mem_succ hZF x d).mp hx with hxd | hxd
  · obtain ⟨y, hxy⟩ := hf.2 x hxd
    exact ⟨y, rel_mono (update_extends hZF f d b) hxy⟩
  · subst x
    exact ⟨b, rel_update_at hZF f d b⟩

theorem restrict_update_at_domain (hZF : ZFModel E) {f d B b : M}
    (hf : IsRelation E f d B) : restrict hZF (update hZF f d b) d = f := by
  rw [restrict_update_of_not_mem hZF f d b d (not_mem_self hZF d)]
  exact restrict_eq_self hZF hf

/-- Earlier ordinal histories are preserved when the value at d is appended. -/
theorem restrict_update_before_domain (hZF : ZFModel E) {f d i b : M}
    (hd : IsOrdinal E d) (hi : E i d) :
    restrict hZF (update hZF f d b) i = restrict hZF f i := by
  apply restrict_update_of_not_mem hZF
  intro hdi
  exact not_mem_self hZF d (hd.1 i hi d hdi)

end Boffa.InternalFunctionRestrictions
