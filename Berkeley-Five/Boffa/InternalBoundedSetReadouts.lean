import Boffa.InternalBoundedAbsoluteness

/-!
# Bounded pairing descriptions and elementary set readouts

Singletons, unordered pairs and Kuratowski pairs have bounded graph
descriptions. In the ordered-pair description the two witness sets are
explicitly bounded by the pair itself. Simple membership readouts for
pairing and union then agree with their ambient sets in every internally
transitive stage containing their input parameters.

These are standard formula facts. This module does not add term instructions
or assume that arbitrary ambient formulas are absolute.
-/

namespace Boffa.InternalBoundedSetReadouts

open MembershipLanguage InternalSets InternalOrdinals InternalFormulaCompilation
  InternalBoundedAbsoluteness

universe u
variable {M : Type u} {E : M → M → Prop}

def singletonAt {n : ℕ} (s a : Fin n) : BoundedFormula n :=
  (BoundedFormula.member a s).and
    (.allIn s (.equal 0 a.succ))

@[simp] theorem realize_singletonAt (E : M → M → Prop) {n : ℕ}
    (s a : Fin n) (env : Fin n → M) :
    Realize E (singletonAt s a).toFormula env ↔ IsSingleton E (env s) (env a) := by
  simp only [singletonAt, BoundedFormula.toFormula_and, realize_and, realize_allIn,
    BoundedFormula.toFormula, Realize]
  change (E (env a) (env s) ∧ ∀ x : M, E x (env s) → x = env a) ↔ _
  constructor
  · rintro ⟨ha, hall⟩ x
    exact ⟨hall x, fun hx => hx.symm ▸ ha⟩
  · intro h
    exact ⟨(h (env a)).mpr rfl, fun x hx => (h x).mp hx⟩

def pairAt {n : ℕ} (p a b : Fin n) : BoundedFormula n :=
  (BoundedFormula.member a p).and ((BoundedFormula.member b p).and
    (.allIn p ((BoundedFormula.equal 0 a.succ).or (.equal 0 b.succ))))

@[simp] theorem realize_pairAt (E : M → M → Prop) {n : ℕ}
    (p a b : Fin n) (env : Fin n → M) :
    Realize E (pairAt p a b).toFormula env ↔ IsPair E (env p) (env a) (env b) := by
  simp only [pairAt, BoundedFormula.toFormula_and, realize_and, realize_allIn,
    BoundedFormula.toFormula_or, realize_or, BoundedFormula.toFormula, Realize]
  change (E (env a) (env p) ∧ E (env b) (env p) ∧
    ∀ x : M, E x (env p) → x = env a ∨ x = env b) ↔ _
  constructor
  · rintro ⟨ha, hb, hall⟩ x
    refine ⟨hall x, ?_⟩
    rintro (rfl | rfl)
    · exact ha
    · exact hb
  · intro h
    exact ⟨(h (env a)).mpr (Or.inl rfl), (h (env b)).mpr (Or.inr rfl),
      fun x hx => (h x).mp hx⟩

/-- Both intermediate witnesses are members of the displayed pair. -/
def orderedPairAt {n : ℕ} (p a b : Fin n) : BoundedFormula n :=
  .existsIn p (.existsIn p.succ
    ((singletonAt 1 a.succ.succ).and
      ((pairAt 0 a.succ.succ b.succ.succ).and (pairAt p.succ.succ 1 0))))

@[simp] theorem realize_orderedPairAt (E : M → M → Prop) {n : ℕ}
    (p a b : Fin n) (env : Fin n → M) :
    Realize E (orderedPairAt p a b).toFormula env ↔
      IsOrderedPair E (env p) (env a) (env b) := by
  simp only [orderedPairAt, realize_existsIn, BoundedFormula.toFormula_and,
    realize_and, realize_singletonAt, realize_pairAt]
  change (∃ s : M, E s (env p) ∧ ∃ t : M, E t (env p) ∧
    IsSingleton E s (env a) ∧ IsPair E t (env a) (env b) ∧ IsPair E (env p) s t) ↔ _
  constructor
  · rintro ⟨s, _, t, _, hs, ht, hp⟩
    exact ⟨s, t, hs, ht, hp⟩
  · rintro ⟨s, t, hs, ht, hp⟩
    exact ⟨s, (hp s).mpr (Or.inl rfl), t, (hp t).mpr (Or.inr rfl), hs, ht, hp⟩

theorem realizeWithin_orderedPairAt {V : M} (hV : Transitive E V) {n : ℕ}
    (p a b : Fin n) (env : Fin n → M) (henv : ∀ i : Fin n, E (env i) V) :
    RealizeWithin E V (orderedPairAt p a b).toFormula env ↔
      IsOrderedPair E (env p) (env a) (env b) :=
  (realizeWithin_iff hV _ env henv).trans (realize_orderedPairAt E p a b env)

/-- Slots `[z,a,b]`, describing membership in the unordered pair. -/
def pairMember : BoundedFormula 3 :=
  (BoundedFormula.equal 0 1).or (.equal 0 2)

/-- Slots `[z,A,B]`, describing membership in the binary union. -/
def binaryUnionMember : BoundedFormula 3 :=
  (BoundedFormula.member 0 1).or (.member 0 2)

/-- Slots `[z,A]`; the witness context is `[a,z,A]`. -/
def unionMember : BoundedFormula 2 :=
  .existsIn 1 (.member 1 0)

@[simp] theorem realize_pairMember (hZF : ZFModel E) (env : Fin 3 → M) :
    Realize E pairMember.toFormula env ↔ E (env 0) (pair hZF (env 1) (env 2)) := by
  simp only [pairMember, BoundedFormula.toFormula_or, realize_or,
    BoundedFormula.toFormula, Realize]
  exact (mem_pair hZF (env 0) (env 1) (env 2)).symm

@[simp] theorem realize_binaryUnionMember (hZF : ZFModel E) (env : Fin 3 → M) :
    Realize E binaryUnionMember.toFormula env ↔
      E (env 0) (binaryUnion hZF (env 1) (env 2)) := by
  simp only [binaryUnionMember, BoundedFormula.toFormula_or, realize_or,
    BoundedFormula.toFormula, Realize]
  exact (mem_binaryUnion hZF (env 0) (env 1) (env 2)).symm

@[simp] theorem realize_unionMember (hZF : ZFModel E) (env : Fin 2 → M) :
    Realize E unionMember.toFormula env ↔ E (env 0) (union hZF (env 1)) := by
  simp only [unionMember, realize_existsIn, BoundedFormula.toFormula, Realize]
  exact (mem_union hZF (env 0) (env 1)).symm

/-- The exact bounded-subset equation expected by standard-formula adequacy. -/
theorem pair_membership_within (hZF : ZFModel E) {V a b : M}
    (hV : Transitive E V) (ha : E a V) (hb : E b V) (z : M) :
    E z (pair hZF a b) ↔ E z V ∧
      RealizeWithin E V pairMember.toFormula (extend z (extend a (extend b Fin.elim0))) := by
  have habs : ∀ hz : E z V,
      RealizeWithin E V pairMember.toFormula (extend z (extend a (extend b Fin.elim0))) ↔
        E z (pair hZF a b) := by
    intro hz
    exact (realizeWithin_iff hV _ _ (Fin.cases hz
      (Fin.cases ha (Fin.cases hb (fun j => Fin.elim0 j))))).trans
      (realize_pairMember hZF _)
  constructor
  · intro hz
    have hzV : E z V := by
      rcases (mem_pair hZF z a b).mp hz with rfl | rfl
      · exact ha
      · exact hb
    exact ⟨hzV, (habs hzV).mpr hz⟩
  · rintro ⟨hzV, hz⟩
    exact (habs hzV).mp hz

theorem binaryUnion_membership_within (hZF : ZFModel E) {V A B : M}
    (hV : Transitive E V) (hA : E A V) (hB : E B V) (z : M) :
    E z (binaryUnion hZF A B) ↔ E z V ∧
      RealizeWithin E V binaryUnionMember.toFormula (extend z (extend A (extend B Fin.elim0))) := by
  have habs : ∀ hz : E z V,
      RealizeWithin E V binaryUnionMember.toFormula
        (extend z (extend A (extend B Fin.elim0))) ↔ E z (binaryUnion hZF A B) := by
    intro hz
    exact (realizeWithin_iff hV _ _ (Fin.cases hz
      (Fin.cases hA (Fin.cases hB (fun j => Fin.elim0 j))))).trans
      (realize_binaryUnionMember hZF _)
  constructor
  · intro hz
    have hzV : E z V := by
      rcases (mem_binaryUnion hZF z A B).mp hz with hz | hz
      · exact hV A hA z hz
      · exact hV B hB z hz
    exact ⟨hzV, (habs hzV).mpr hz⟩
  · rintro ⟨hzV, hz⟩
    exact (habs hzV).mp hz

theorem union_membership_within (hZF : ZFModel E) {V A : M}
    (hV : Transitive E V) (hA : E A V) (z : M) :
    E z (union hZF A) ↔ E z V ∧
      RealizeWithin E V unionMember.toFormula (extend z (extend A Fin.elim0)) := by
  have habs : ∀ hz : E z V,
      RealizeWithin E V unionMember.toFormula (extend z (extend A Fin.elim0)) ↔
        E z (union hZF A) := by
    intro hz
    exact (realizeWithin_iff hV _ _
      (Fin.cases hz (Fin.cases hA (fun j => Fin.elim0 j)))).trans
      (realize_unionMember hZF _)
  constructor
  · intro hz
    obtain ⟨a, ha, hza⟩ := (mem_union hZF z A).mp hz
    have hzV : E z V := hV a (hV A hA a ha) z hza
    exact ⟨hzV, (habs hzV).mpr ((mem_union hZF z A).mpr ⟨a, ha, hza⟩)⟩
  · rintro ⟨hzV, hz⟩
    exact (habs hzV).mp hz

end Boffa.InternalBoundedSetReadouts
