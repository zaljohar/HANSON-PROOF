import Boffa.InternalTermInstructions
import Boffa.InternalRelationOperations

/-!
# Actual parameter graphs read from term-evaluation histories

The whole graph is specified by relational composition. Typed actual
reference and history graphs yield an actual unique parameter graph.
No external list or externally chosen value family is substituted.
-/

namespace Boffa.InternalTermValues

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFunctionUpdates InternalUnboundedFunctions
  InternalFiniteSequences InternalFormulaCodes

universe u
variable {M : Type u} {E : M → M → Prop}

def Values (E : M → M → Prop) (h r s : M) : Prop :=
  ∀ z : M, E z s ↔ ∃ k i x : M,
    IsOrderedPair E z k x ∧ Rel E r k i ∧ Rel E h i x

/-- Slots `[h,r,s]`; the body binds `[x,i,k,z,h,r,s]`. -/
def valuesFormula : Formula 3 :=
  .all ((Formula.member 0 3).iff
    ((((orderedPairAt 3 2 0).and ((relAt 5 2 1).and (relAt 4 1 0))).exists_).exists_).exists_)

@[simp] theorem realize_valuesFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E valuesFormula env ↔ Values E (env 0) (env 1) (env 2) := by
  simp only [valuesFormula, realize_iff, realize_exists, realize_and,
    realize_orderedPairAt, realize_relAt, Realize, Values]
  rfl

def valuesAt {n : ℕ} (h r s : Fin n) : Formula n :=
  valuesFormula.rename (ternaryVars h r s)

@[simp] theorem realize_valuesAt (E : M → M → Prop) {n : ℕ}
    (h r s : Fin n) (env : Fin n → M) :
    Realize E (valuesAt h r s) env ↔ Values E (env h) (env r) (env s) := by
  simp only [valuesAt, realize_rename, realize_valuesFormula]
  rfl

theorem values_unique (hZF : ZFModel E) {h r s t : M}
    (hs : Values E h r s) (ht : Values E h r t) : s = t :=
  hZF.extensionality s t (fun z => (hs z).trans (ht z).symm)

theorem rel_values (hZF : ZFModel E) {h r s : M} (hs : Values E h r s) (k x : M) :
    Rel E s k x ↔ ∃ i : M, Rel E r k i ∧ Rel E h i x := by
  rw [rel_iff_mem_orderedPair hZF, hs]
  constructor
  · rintro ⟨a, i, y, hp, hai, hiy⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF k x a y).mp
      ((isOrderedPair_iff hZF _ a y).mp hp)
    exact ⟨i, hai, hiy⟩
  · rintro ⟨i, hki, hix⟩
    exact ⟨k, i, x, (isOrderedPair_iff hZF _ k x).mpr rfl, hki, hix⟩

theorem values_compose (hZF : ZFModel E) {h r m n T : M}
    (hr : IsFunction E r m n) (hh : IsFunction E h n T) :
    Values E h r (compose hZF r h m T) := by
  intro z
  constructor
  · intro hz
    obtain ⟨k, hk, x, hx, hp⟩ := compose_relation hZF r h m T z hz
    obtain ⟨i, hki, hix⟩ := (rel_compose hZF hr.1.1 hh.1.1 k x).mp ⟨z, hp, hz⟩
    exact ⟨k, i, x, hp, hki, hix⟩
  · rintro ⟨k, i, x, hp, hki, hix⟩
    have hrel := (rel_compose hZF hr.1.1 hh.1.1 k x).mpr ⟨i, hki, hix⟩
    have hz := (rel_iff_mem_orderedPair hZF _ k x).mp hrel
    exact ((isOrderedPair_iff hZF z k x).mp hp).symm ▸ hz

theorem exists_unique_values (hZF : ZFModel E) {h r m n : M}
    (hr : IsFunction E r m n) (hh : IsFunctionOn E h n) :
    ∃! s : M, Values E h r s := by
  obtain ⟨T, hhT⟩ := functionOn_bound hZF hh
  exact ⟨compose hZF r h m T, values_compose hZF hr hhT,
    fun s hs => values_unique hZF hs (values_compose hZF hr hhT)⟩

theorem values_functionOn (hZF : ZFModel E) {h r s m n : M}
    (hr : IsFunction E r m n) (hh : IsFunctionOn E h n) (hs : Values E h r s) :
    IsFunctionOn E s m := by
  obtain ⟨T, hhT⟩ := functionOn_bound hZF hh
  have heq := values_unique hZF hs (values_compose hZF hr hhT)
  rw [heq]
  exact functionOn_of_function (function_compose hZF hr hhT)

theorem values_finite (hZF : ZFModel E) {h r s n : M}
    (hr : IsFiniteSequence E r n) (hh : IsFunctionOn E h n) (hs : Values E h r s) :
    ∃ T : M, IsFiniteSequence E s T := by
  obtain ⟨m, hm, hr⟩ := hr
  obtain ⟨T, hsT⟩ := functionOn_bound hZF (values_functionOn hZF hr hh hs)
  exact ⟨T, m, hm, hsT⟩

/-- A represented value graph is exactly the readout of its reference graph. -/
theorem values_of_functions (hZF : ZFModel E) {h r s m n T : M}
    (hr : IsFunction E r m n) (hh : IsFunctionOn E h n) (hs : IsFunction E s m T)
    (hread : ∀ k i x : M, Rel E r k i → Rel E s k x → Rel E h i x) :
    Values E h r s := by
  intro z
  constructor
  · intro hz
    obtain ⟨k, hk, x, _, hp⟩ := hs.1.1 z hz
    obtain ⟨i, hki⟩ := hr.2 k hk
    exact ⟨k, i, x, hp, hki, hread k i x hki ⟨z, hp, hz⟩⟩
  · rintro ⟨k, i, x, hp, hki, hix⟩
    obtain ⟨y, hky⟩ := hs.2 k (rel_typed hZF hr.1.1 hki).1
    have hxy := hh.2.1 i x y hix (hread k i y hki hky)
    subst y
    exact ((isOrderedPair_iff hZF z k x).mp hp).symm ▸
      (rel_iff_mem_orderedPair hZF s k x).mp hky

/-- Extending a functional history preserves the whole readout of old references. -/
theorem values_history_extension (hZF : ZFModel E) {h g r s m n : M}
    (hr : IsFunction E r m n) (hh : IsFunctionOn E h n)
    (hg : IsFunctional E g) (hsub : Subset E h g) (hs : Values E h r s) :
    Values E g r s := by
  intro z
  rw [hs z]
  constructor
  · rintro ⟨k, i, x, hp, hki, hix⟩
    exact ⟨k, i, x, hp, hki, rel_mono hsub hix⟩
  · rintro ⟨k, i, x, hp, hki, hix⟩
    obtain ⟨y, hiy⟩ := hh.2.2 i (rel_typed hZF hr.1.1 hki).2
    have hxy := hg i x y hix (rel_mono hsub hiy)
    exact ⟨k, i, x, hp, hki, hxy ▸ hiy⟩

end Boffa.InternalTermValues
