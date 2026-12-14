import Boffa.InternalTermExtensions

/-!
# Actual substitution of a finite leaf-value table

A symbolic leaf refers to an index in an actual parameter graph. Replacing
such leaves by their values, while keeping applications unchanged, gives
an actual unique program graph by Replacement. The whole substitution
relation is one fixed standard formula.
-/

namespace Boffa.InternalTermSubstitution

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFormulaCodes InternalFiniteSequences InternalOrdinals InternalOmega
  InternalFunctionUpdates InternalFunctionRestrictions InternalUnboundedFunctions
  InternalRelationOperations InternalTermInstructions InternalTermValues
  InternalTermEvaluation InternalTermExtensions

universe u
variable {M : Type u} {E : M → M → Prop}

def Substitute (E : M → M → Prop) (v inst c : M) : Prop :=
  (∃ i x : M, Leaf E inst i ∧ Rel E v i x ∧ Leaf E c x) ∨
  (∃ α e r : M, Apply E inst α e r ∧ c = inst)

/-- Slots `[v,inst,c]`. -/
def substituteFormula : Formula 3 :=
  (((leafAt 3 1).and ((relAt 2 1 0).and (leafAt 4 0))).exists_.exists_).or
    (((applyAt 4 2 1 0).and (Formula.equal 5 4)).exists_.exists_.exists_)

@[simp] theorem realize_substituteFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E substituteFormula env ↔ Substitute E (env 0) (env 1) (env 2) := by
  simp only [substituteFormula, realize_or, realize_exists, realize_and,
    realize_leafAt, realize_relAt, realize_applyAt, Realize, Substitute]
  rfl

def substituteAt {n : ℕ} (v inst c : Fin n) : Formula n :=
  substituteFormula.rename (ternaryVars v inst c)

@[simp] theorem realize_substituteAt (E : M → M → Prop) {n : ℕ}
    (v inst c : Fin n) (env : Fin n → M) :
    Realize E (substituteAt v inst c) env ↔ Substitute E (env v) (env inst) (env c) := by
  simp only [substituteAt, realize_rename, realize_substituteFormula]
  rfl

theorem substitute_unique (hZF : ZFModel E) {v inst c d : M}
    (hv : IsFunctional E v) (hc : Substitute E v inst c) (hd : Substitute E v inst d) :
    c = d := by
  rcases hc with ⟨i, x, hi, hix, hc⟩ | ⟨α, e, r, hi, rfl⟩
  · rcases hd with ⟨j, y, hj, hjy, hd⟩ | ⟨α, e, r, hj, _⟩
    · have hij := leaf_unique hZF hi hj
      subst j
      have hxy := hv i x y hix hjy
      subst y
      exact ((leaf_iff_eq hZF c x).mp hc).trans ((leaf_iff_eq hZF d x).mp hd).symm
    · exact False.elim (leaf_not_apply hZF hi hj)
  · rcases hd with ⟨i, x, hj, _, _⟩ | ⟨β, d, s, _, rfl⟩
    · exact False.elim (leaf_not_apply hZF hj hi)
    · rfl

theorem exists_substitute_valid (hZF : ZFModel E) {v m B i inst : M}
    (hv : IsFunction E v m B) (hi : ValidAt E m i inst) :
    ∃ c : M, Substitute E v inst c ∧ ValidAt E B i c := by
  rcases hi with ⟨j, hj, hjm⟩ | ⟨α, e, r, hi, hα, he, hr⟩
  · obtain ⟨x, hjx⟩ := hv.2 j hjm
    exact ⟨leaf hZF x, Or.inl ⟨j, x, hj, hjx, leaf_spec hZF x⟩,
      Or.inl ⟨x, leaf_spec hZF x, (rel_typed hZF hv.1.1 hjx).2⟩⟩
  · exact ⟨inst, Or.inr ⟨α, e, r, hi, rfl⟩, Or.inr ⟨α, e, r, hi, hα, he, hr⟩⟩

def Substitution (E : M → M → Prop) (v t p n : M) : Prop :=
  ∀ z : M, E z p ↔ ∃ i inst c : M,
    E i n ∧ Rel E t i inst ∧ Substitute E v inst c ∧ IsOrderedPair E z i c

/-- Slots `[v,t,p,n]`. -/
def substitutionFormula : Formula 4 :=
  .all ((Formula.member 0 3).iff
    (((Formula.member 2 7).and ((relAt 5 2 1).and
      ((substituteAt 4 1 0).and (orderedPairAt 3 2 0)))).exists_.exists_.exists_))

@[simp] theorem realize_substitutionFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E substitutionFormula env ↔
      Substitution E (env 0) (env 1) (env 2) (env 3) := by
  simp only [substitutionFormula, realize_iff, realize_exists, realize_and,
    realize_relAt, realize_substituteAt, realize_orderedPairAt, Realize, Substitution]
  rfl

def substitutionAt {n : ℕ} (v t p m : Fin n) : Formula n :=
  substitutionFormula.rename (fourVars v t p m)

@[simp] theorem realize_substitutionAt (E : M → M → Prop) {n : ℕ}
    (v t p m : Fin n) (env : Fin n → M) :
    Realize E (substitutionAt v t p m) env ↔
      Substitution E (env v) (env t) (env p) (env m) := by
  simp only [substitutionAt, realize_rename, realize_substitutionFormula]
  rfl

theorem substitution_unique (hZF : ZFModel E) {v t p q n : M}
    (hp : Substitution E v t p n) (hq : Substitution E v t q n) : p = q :=
  hZF.extensionality p q (fun z => (hp z).trans (hq z).symm)

theorem rel_substitution (hZF : ZFModel E) {v t p n : M}
    (hp : Substitution E v t p n) (i c : M) :
    Rel E p i c ↔ E i n ∧ ∃ inst : M, Rel E t i inst ∧ Substitute E v inst c := by
  rw [rel_iff_mem_orderedPair hZF, hp]
  constructor
  · rintro ⟨j, inst, d, hj, hji, hd, hpair⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF i c j d).mp
      ((isOrderedPair_iff hZF _ j d).mp hpair)
    exact ⟨hj, inst, hji, hd⟩
  · rintro ⟨hi, inst, hti, hc⟩
    exact ⟨i, inst, c, hi, hti, hc, (isOrderedPair_iff hZF _ i c).mpr rfl⟩

/-- Replacement's input/output order `[i,c,t,v]`. -/
def substitutionRelFormula : Formula 4 :=
  ((relAt 3 1 0).and (substituteAt 4 0 2)).exists_

@[simp] theorem realize_substitutionRelFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E substitutionRelFormula env ↔
      ∃ inst : M, Rel E (env 2) (env 0) inst ∧ Substitute E (env 3) inst (env 1) := by
  simp only [substitutionRelFormula, realize_exists, realize_and,
    realize_relAt, realize_substituteAt]
  rfl

theorem exists_substitution (hZF : ZFModel E) {v m B t n : M}
    (hv : IsFunction E v m B) (ht : InternalTermInstructions.IsProgram E m t n) :
    ∃ p : M, Substitution E v t p n ∧ InternalTermInstructions.IsProgram E B p n := by
  have hu : ∀ i c d : M, E i n →
      (∃ inst, Rel E t i inst ∧ Substitute E v inst c) →
      (∃ inst, Rel E t i inst ∧ Substitute E v inst d) → c = d := by
    rintro i c d _ ⟨inst, hi, hc⟩ ⟨inst', hi', hd⟩
    have hinst := ht.2.1.2.1 i inst inst' hi hi'
    subst inst'
    exact substitute_unique hZF hv.1.2 hc hd
  have htotal : ∀ i : M, E i n → ∃! c : M,
      Realize E substitutionRelFormula (extend i (extend c (params2 t v))) := by
    intro i hi
    obtain ⟨inst, hii⟩ := ht.2.1.2.2 i hi
    obtain ⟨c, hc, _⟩ := exists_substitute_valid hZF hv (ht.2.2 i inst hii)
    refine ⟨c, (realize_substitutionRelFormula E _).mpr ⟨inst, hii, hc⟩, ?_⟩
    intro d hd
    exact hu i d c hi ((realize_substitutionRelFormula E _).mp hd) ⟨inst, hii, hc⟩
  obtain ⟨R, hR⟩ := hZF.replacement 2 substitutionRelFormula (params2 t v) n htotal
  let p := graph hZF substitutionRelFormula (params2 t v) n R
  have hp : IsFunction E p n R := by
    apply graph_function hZF substitutionRelFormula (params2 t v) n R
    · intro i c d hi _ _ hc hd
      exact hu i c d hi ((realize_substitutionRelFormula E _).mp hc)
        ((realize_substitutionRelFormula E _).mp hd)
    · intro i hi
      obtain ⟨c, hc, _⟩ := htotal i hi
      exact ⟨c, (hR c).mpr ⟨i, hi, hc⟩, hc⟩
  have hrel : ∀ i c : M, Rel E p i c ↔
      E i n ∧ ∃ inst : M, Rel E t i inst ∧ Substitute E v inst c := by
    intro i c
    rw [rel_graph hZF, realize_substitutionRelFormula]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · rintro ⟨hi, hinst⟩
      exact ⟨hi, (hR c).mpr ⟨i, hi, (realize_substitutionRelFormula E _).mpr hinst⟩, hinst⟩
  have hsub : Substitution E v t p n := by
    intro z
    constructor
    · intro hz
      obtain ⟨i, hi, c, _, hpair⟩ := hp.1.1 z hz
      obtain ⟨_, inst, hti, hc⟩ := (hrel i c).mp ⟨z, hpair, hz⟩
      exact ⟨i, inst, c, hi, hti, hc, hpair⟩
    · rintro ⟨i, inst, c, hi, hti, hc, hpair⟩
      exact ((isOrderedPair_iff hZF z i c).mp hpair).symm ▸
        (rel_iff_mem_orderedPair hZF p i c).mp ((hrel i c).mpr ⟨hi, inst, hti, hc⟩)
  refine ⟨p, hsub, ht.1, functionOn_of_function hp, ?_⟩
  intro i c hic
  obtain ⟨_, inst, hti, hc⟩ := (hrel i c).mp hic
  obtain ⟨d, hd, hvalid⟩ := exists_substitute_valid hZF hv (ht.2.2 i inst hti)
  exact (substitute_unique hZF hv.1.2 hd hc) ▸ hvalid

theorem exists_unique_substitution (hZF : ZFModel E) {v m B t n : M}
    (hv : IsFunction E v m B) (ht : InternalTermInstructions.IsProgram E m t n) :
    ∃! p : M, Substitution E v t p n ∧ InternalTermInstructions.IsProgram E B p n := by
  obtain ⟨p, hp, hvalid⟩ := exists_substitution hZF hv ht
  exact ⟨p, ⟨hp, hvalid⟩, fun q hq => substitution_unique hZF hq.1 hp⟩

end Boffa.InternalTermSubstitution
