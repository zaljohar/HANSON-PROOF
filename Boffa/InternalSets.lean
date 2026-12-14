import Boffa.FormulaOperations

/-!
# Actual elementary set operations inside an arbitrary ZF structure

Every operation below returns an element of the given carrier. Its existence
is obtained from the corresponding axiom of `ZFModel`, and Extensionality
proves uniqueness from its membership condition. Ordered pairs are the
internal Kuratowski pairs, with their coordinate injectivity proved directly.

The membership relation may be externally ill-founded. Foundation is used
only through its internal set formulation, including the proof that an
object is not a member of itself. No ambient `ZFSet` or external recursive
interpretation of the carrier is used.
-/

namespace Boffa.InternalSets

open MembershipLanguage

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def empty (hZF : ZFModel E) : M :=
  Classical.choose hZF.empty_set

@[simp]
theorem mem_empty (hZF : ZFModel E) (x : M) : ¬ E x (empty hZF) :=
  Classical.choose_spec hZF.empty_set x

noncomputable def pair (hZF : ZFModel E) (a b : M) : M :=
  Classical.choose (hZF.pairing a b)

@[simp]
theorem mem_pair (hZF : ZFModel E) (x a b : M) :
    E x (pair hZF a b) ↔ x = a ∨ x = b :=
  Classical.choose_spec (hZF.pairing a b) x

noncomputable def singleton (hZF : ZFModel E) (a : M) : M :=
  pair hZF a a

@[simp]
theorem mem_singleton (hZF : ZFModel E) (x a : M) :
    E x (singleton hZF a) ↔ x = a := by
  simp only [singleton, mem_pair, or_self]

noncomputable def union (hZF : ZFModel E) (A : M) : M :=
  Classical.choose (hZF.union A)

@[simp]
theorem mem_union (hZF : ZFModel E) (x A : M) :
    E x (union hZF A) ↔ ∃ y : M, E y A ∧ E x y :=
  Classical.choose_spec (hZF.union A) x

noncomputable def binaryUnion (hZF : ZFModel E) (A B : M) : M :=
  union hZF (pair hZF A B)

@[simp]
theorem mem_binaryUnion (hZF : ZFModel E) (x A B : M) :
    E x (binaryUnion hZF A B) ↔ E x A ∨ E x B := by
  rw [binaryUnion, mem_union hZF]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases (mem_pair hZF y A B).mp hy with rfl | rfl
    · exact Or.inl hxy
    · exact Or.inr hxy
  · rintro (hA | hB)
    · exact ⟨A, (mem_pair hZF A A B).mpr (Or.inl rfl), hA⟩
    · exact ⟨B, (mem_pair hZF B A B).mpr (Or.inr rfl), hB⟩

noncomputable def power (hZF : ZFModel E) (A : M) : M :=
  Classical.choose (hZF.power_set A)

@[simp]
theorem mem_power (hZF : ZFModel E) (x A : M) :
    E x (power hZF A) ↔ Subset E x A :=
  Classical.choose_spec (hZF.power_set A) x

noncomputable def insert (hZF : ZFModel E) (a A : M) : M :=
  binaryUnion hZF (singleton hZF a) A

@[simp]
theorem mem_insert (hZF : ZFModel E) (x a A : M) :
    E x (insert hZF a A) ↔ x = a ∨ E x A := by
  simp only [insert, mem_binaryUnion, mem_singleton]

noncomputable def succ (hZF : ZFModel E) (A : M) : M :=
  insert hZF A A

@[simp]
theorem mem_succ (hZF : ZFModel E) (x A : M) :
    E x (succ hZF A) ↔ E x A ∨ x = A := by
  simp only [succ, mem_insert, or_comm]

/-- Raw first-order characterization, with output first. -/
def IsPair (E : M → M → Prop) (p a b : M) : Prop :=
  ∀ x : M, E x p ↔ x = a ∨ x = b

def IsSingleton (E : M → M → Prop) (s a : M) : Prop :=
  ∀ x : M, E x s ↔ x = a

theorem isPair_pair (hZF : ZFModel E) (a b : M) : IsPair E (pair hZF a b) a b :=
  fun x => mem_pair hZF x a b

theorem isSingleton_singleton (hZF : ZFModel E) (a : M) :
    IsSingleton E (singleton hZF a) a := fun x => mem_singleton hZF x a

theorem empty_unique (hZF : ZFModel E) {e : M} (he : ∀ x : M, ¬ E x e) :
    e = empty hZF := by
  apply hZF.extensionality
  intro x
  exact iff_of_false (he x) (mem_empty hZF x)

theorem isPair_iff (hZF : ZFModel E) (p a b : M) :
    IsPair E p a b ↔ p = pair hZF a b := by
  constructor
  · intro hp
    apply hZF.extensionality
    intro x
    exact (hp x).trans (mem_pair hZF x a b).symm
  · intro hp
    subst p
    exact isPair_pair hZF a b

theorem isSingleton_iff (hZF : ZFModel E) (s a : M) :
    IsSingleton E s a ↔ s = singleton hZF a := by
  constructor
  · intro hs
    apply hZF.extensionality
    intro x
    exact (hs x).trans (mem_singleton hZF x a).symm
  · intro hs
    subst s
    exact isSingleton_singleton hZF a

theorem union_unique (hZF : ZFModel E) {A z : M}
    (hz : ∀ x : M, E x z ↔ ∃ y : M, E y A ∧ E x y) : z = union hZF A := by
  apply hZF.extensionality
  intro x
  exact (hz x).trans (mem_union hZF x A).symm

theorem binaryUnion_unique (hZF : ZFModel E) {A B z : M}
    (hz : ∀ x : M, E x z ↔ E x A ∨ E x B) : z = binaryUnion hZF A B := by
  apply hZF.extensionality
  intro x
  exact (hz x).trans (mem_binaryUnion hZF x A B).symm

theorem power_unique (hZF : ZFModel E) {A z : M}
    (hz : IsPowerset E A z) : z = power hZF A := by
  apply hZF.extensionality
  intro x
  exact (hz x).trans (mem_power hZF x A).symm

theorem pair_right_cancel (hZF : ZFModel E) {a b c : M}
    (h : pair hZF a b = pair hZF a c) : b = c := by
  have hb : b = a ∨ b = c := by
    apply (mem_pair hZF b a c).mp
    rw [← h]
    exact (mem_pair hZF b a b).mpr (Or.inr rfl)
  rcases hb with hba | hbc
  · have hc : c = a ∨ c = b := by
      apply (mem_pair hZF c a b).mp
      rw [h]
      exact (mem_pair hZF c a c).mpr (Or.inr rfl)
    have hca : c = a := hc.elim id (fun hcb => hcb.trans hba)
    exact hba.trans hca.symm
  · exact hbc

noncomputable def orderedPair (hZF : ZFModel E) (a b : M) : M :=
  pair hZF (singleton hZF a) (pair hZF a b)

@[simp]
theorem mem_orderedPair (hZF : ZFModel E) (x a b : M) :
    E x (orderedPair hZF a b) ↔ x = singleton hZF a ∨ x = pair hZF a b :=
  mem_pair hZF x (singleton hZF a) (pair hZF a b)

theorem first_mem_of_mem_orderedPair (hZF : ZFModel E) (a b : M) {x : M}
    (hx : E x (orderedPair hZF a b)) : E a x := by
  rcases (mem_orderedPair hZF x a b).mp hx with rfl | rfl
  · exact (mem_singleton hZF a a).mpr rfl
  · exact (mem_pair hZF a a b).mpr (Or.inl rfl)

theorem union_orderedPair (hZF : ZFModel E) (a b : M) :
    union hZF (orderedPair hZF a b) = pair hZF a b := by
  apply hZF.extensionality
  intro x
  rw [mem_union hZF]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases (mem_orderedPair hZF y a b).mp hy with rfl | rfl
    · exact (mem_pair hZF x a b).mpr (Or.inl ((mem_singleton hZF x a).mp hxy))
    · exact hxy
  · intro hx
    exact ⟨pair hZF a b, (mem_orderedPair hZF (pair hZF a b) a b).mpr (Or.inr rfl), hx⟩

theorem orderedPair_eq_iff (hZF : ZFModel E) (a b c d : M) :
    orderedPair hZF a b = orderedPair hZF c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hs : E (singleton hZF a) (orderedPair hZF c d) := by
      rw [← h]
      exact (mem_orderedPair hZF (singleton hZF a) a b).mpr (Or.inl rfl)
    have hca : c = a := (mem_singleton hZF c a).mp
      (first_mem_of_mem_orderedPair hZF c d hs)
    subst c
    have hp := congrArg (union hZF) h
    rw [union_orderedPair, union_orderedPair] at hp
    exact ⟨rfl, pair_right_cancel hZF hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem orderedPair_injective (hZF : ZFModel E) :
    Function.Injective (fun ab : M × M => orderedPair hZF ab.1 ab.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF a b c d).mp h
  rfl

/-- The standard first-order description of a Kuratowski pair. -/
def IsOrderedPair (E : M → M → Prop) (p a b : M) : Prop :=
  ∃ s t : M, IsSingleton E s a ∧ IsPair E t a b ∧ IsPair E p s t

theorem isOrderedPair_iff (hZF : ZFModel E) (p a b : M) :
    IsOrderedPair E p a b ↔ p = orderedPair hZF a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs' := (isSingleton_iff hZF s a).mp hs
    have ht' := (isPair_iff hZF t a b).mp ht
    subst s
    subst t
    exact (isPair_iff hZF p (singleton hZF a) (pair hZF a b)).mp hp
  · intro hp
    subst p
    exact ⟨singleton hZF a, pair hZF a b, isSingleton_singleton hZF a,
      isPair_pair hZF a b, isPair_pair hZF (singleton hZF a) (pair hZF a b)⟩

theorem not_mem_self (hZF : ZFModel E) (a : M) : ¬ E a a := by
  intro haa
  have ha : E a (singleton hZF a) := (mem_singleton hZF a a).mpr rfl
  obtain ⟨x, hx, hmin⟩ := hZF.foundation (singleton hZF a) ⟨a, ha⟩
  have hxa := (mem_singleton hZF x a).mp hx
  subst x
  exact hmin a haa ha

theorem empty_ne_singleton (hZF : ZFModel E) (a : M) :
    empty hZF ≠ singleton hZF a := by
  intro h
  have ha : E a (singleton hZF a) := (mem_singleton hZF a a).mpr rfl
  rw [← h] at ha
  exact mem_empty hZF a ha

/-- Slots are `[output, first member, second member]`. -/
def pairFormula : Formula 3 :=
  .all ((Formula.member 0 1).iff ((Formula.equal 0 2).or (Formula.equal 0 3)))

/-- Slots are `[output, sole member]`. -/
def singletonFormula : Formula 2 :=
  .all ((Formula.member 0 1).iff (Formula.equal 0 2))

theorem realize_pairFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E pairFormula env ↔ IsPair E (env 0) (env 1) (env 2) := by
  change (∀ x : M, Realize E ((Formula.member 0 1).iff
    ((Formula.equal 0 2).or (Formula.equal 0 3))) (extend x env)) ↔ _
  simp only [realize_iff, realize_or, Realize, IsPair]
  rfl

theorem realize_singletonFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E singletonFormula env ↔ IsSingleton E (env 0) (env 1) := by
  change (∀ x : M, Realize E ((Formula.member 0 1).iff
    (Formula.equal 0 2)) (extend x env)) ↔ _
  simp only [realize_iff, Realize, IsSingleton]
  rfl

/-- After binding singleton `s` then unordered pair `t`, the slots are
`[t,s,output,a,b]`. The three renamed predicates use those exact slots. -/
def orderedPairFormula : Formula 3 :=
  (((singletonFormula.rename (Fin.cases 1 (Fin.cases 3 Fin.elim0))).and
    ((pairFormula.rename (Fin.cases 0 (Fin.cases 3 (Fin.cases 4 Fin.elim0)))).and
      (pairFormula.rename (Fin.cases 2 (Fin.cases 1 (Fin.cases 0 Fin.elim0)))))).exists_).exists_

theorem realize_orderedPairFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E orderedPairFormula env ↔ IsOrderedPair E (env 0) (env 1) (env 2) := by
  simp only [orderedPairFormula, realize_exists, realize_and, realize_rename,
    realize_singletonFormula, realize_pairFormula, IsOrderedPair]
  rfl

end Boffa.InternalSets
