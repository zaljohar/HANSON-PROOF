import Boffa.InternalOrdinalUnions
import Boffa.InternalFunctionFormulas

/-!
# The actual internal least inductive set

Infinity and Separation construct the least inductive ground set. Every
induction below is for one explicit standard first-order formula; no arbitrary
external predicate or external natural-number enumeration is identified with
the members of this set. In particular the ground model may be omega-nonstandard.
-/

namespace Boffa.InternalOmega

open MembershipLanguage InternalSets InternalFunctionFormulas InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

def IsEmpty (E : M → M → Prop) (e : M) : Prop := ∀ x : M, ¬ E x e

def IsSuccessor (E : M → M → Prop) (s x : M) : Prop :=
  ∀ y : M, E y s ↔ E y x ∨ y = x

def IsInductive (E : M → M → Prop) (A : M) : Prop :=
  (∃ e : M, IsEmpty E e ∧ E e A) ∧
    ∀ x : M, E x A → ∃ s : M, IsSuccessor E s x ∧ E s A

def IsNatural (E : M → M → Prop) (x : M) : Prop :=
  ∀ A : M, IsInductive E A → E x A

def emptyFormula : Formula 1 := .all (Formula.member 0 1).neg

@[simp] theorem realize_emptyFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E emptyFormula env ↔ IsEmpty E (env 0) := by rfl

def emptyAt {n : ℕ} (e : Fin n) : Formula n := emptyFormula.rename (unaryVars e)

@[simp] theorem realize_emptyAt (E : M → M → Prop) {n : ℕ}
    (e : Fin n) (env : Fin n → M) :
    Realize E (emptyAt e) env ↔ IsEmpty E (env e) := by
  simp only [emptyAt, realize_rename, realize_emptyFormula]
  rfl

def successorFormula : Formula 2 :=
  .all ((Formula.member 0 1).iff ((Formula.member 0 2).or (Formula.equal 0 2)))

@[simp] theorem realize_successorFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E successorFormula env ↔ IsSuccessor E (env 0) (env 1) := by
  simp only [successorFormula, Realize, realize_iff, realize_or, IsSuccessor]
  rfl

def successorAt {n : ℕ} (s x : Fin n) : Formula n :=
  successorFormula.rename (binaryVars s x)

@[simp] theorem realize_successorAt (E : M → M → Prop) {n : ℕ}
    (s x : Fin n) (env : Fin n → M) :
    Realize E (successorAt s x) env ↔ IsSuccessor E (env s) (env x) := by
  simp only [successorAt, realize_rename, realize_successorFormula]
  rfl

def inductiveFormula : Formula 1 :=
  ((emptyAt 0).and (Formula.member 0 1)).exists_ |>.and
    (.all ((Formula.member 0 1).implies
      (((successorAt 0 1).and (Formula.member 0 2)).exists_)))

@[simp] theorem realize_inductiveFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E inductiveFormula env ↔ IsInductive E (env 0) := by
  simp only [inductiveFormula, realize_and, realize_exists, realize_emptyAt,
    Realize, realize_successorAt, IsInductive]
  rfl

def inductiveAt {n : ℕ} (A : Fin n) : Formula n :=
  inductiveFormula.rename (unaryVars A)

@[simp] theorem realize_inductiveAt (E : M → M → Prop) {n : ℕ}
    (A : Fin n) (env : Fin n → M) :
    Realize E (inductiveAt A) env ↔ IsInductive E (env A) := by
  simp only [inductiveAt, realize_rename, realize_inductiveFormula]
  rfl

/-- Membership in every actual inductive ground object. -/
def naturalFormula : Formula 1 :=
  .all ((inductiveAt 0).implies (Formula.member 1 0))

@[simp] theorem realize_naturalFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E naturalFormula env ↔ IsNatural E (env 0) := by
  simp only [naturalFormula, Realize, realize_inductiveAt, IsNatural]
  rfl

theorem isSuccessor_iff (hZF : ZFModel E) (s x : M) :
    IsSuccessor E s x ↔ s = succ hZF x := by
  constructor
  · intro h
    exact hZF.extensionality s (succ hZF x)
      (fun y => (h y).trans (mem_succ hZF y x).symm)
  · rintro rfl
    exact fun y => mem_succ hZF y x

theorem isInductive_iff (hZF : ZFModel E) (A : M) :
    IsInductive E A ↔ E (empty hZF) A ∧ ∀ x : M, E x A → E (succ hZF x) A := by
  constructor
  · rintro ⟨⟨e, he, heA⟩, hs⟩
    refine ⟨empty_unique hZF he ▸ heA, ?_⟩
    intro x hx
    obtain ⟨s, hsx, hsA⟩ := hs x hx
    exact (isSuccessor_iff hZF s x).mp hsx ▸ hsA
  · rintro ⟨he, hs⟩
    exact ⟨⟨empty hZF, mem_empty hZF, he⟩,
      fun x hx => ⟨succ hZF x, fun y => mem_succ hZF y x, hs x hx⟩⟩

theorem exists_inductive (hZF : ZFModel E) : ∃ A : M, IsInductive E A := by
  obtain ⟨A, e, he, heA, hs⟩ := hZF.infinity
  exact ⟨A, ⟨⟨e, he, heA⟩, hs⟩⟩

theorem exists_omega (hZF : ZFModel E) :
    ∃ N : M, ∀ x : M, E x N ↔ IsNatural E x := by
  obtain ⟨A, hA⟩ := exists_inductive hZF
  obtain ⟨N, hN⟩ := hZF.separation 0 naturalFormula Fin.elim0 A
  refine ⟨N, ?_⟩
  intro x
  rw [hN x, realize_naturalFormula]
  change (E x A ∧ IsNatural E x) ↔ IsNatural E x
  exact ⟨fun h => h.2, fun h => ⟨h A hA, h⟩⟩

noncomputable def omega (hZF : ZFModel E) : M := Classical.choose (exists_omega hZF)

@[simp] theorem mem_omega (hZF : ZFModel E) (x : M) :
    E x (omega hZF) ↔ IsNatural E x := Classical.choose_spec (exists_omega hZF) x

theorem omega_subset_inductive (hZF : ZFModel E) {A : M}
    (hA : IsInductive E A) : Subset E (omega hZF) A :=
  fun x hx => (mem_omega hZF x).mp hx A hA

theorem empty_mem_omega (hZF : ZFModel E) : E (empty hZF) (omega hZF) := by
  apply (mem_omega hZF _).mpr
  intro A hA
  exact ((isInductive_iff hZF A).mp hA).1

theorem succ_mem_omega (hZF : ZFModel E) {x : M}
    (hx : E x (omega hZF)) : E (succ hZF x) (omega hZF) := by
  apply (mem_omega hZF _).mpr
  intro A hA
  exact ((isInductive_iff hZF A).mp hA).2 x ((mem_omega hZF x).mp hx A hA)

theorem omega_inductive (hZF : ZFModel E) : IsInductive E (omega hZF) :=
  (isInductive_iff hZF _).mpr ⟨empty_mem_omega hZF, fun _ hx => succ_mem_omega hZF hx⟩

/-- Induction for a fixed standard formula, proved using its actual
separated extension inside omega and least-inductive-set minimality. -/
theorem omega_induction (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 1)) (params : Fin n → M)
    (hzero : Realize E φ (extend (empty hZF) params))
    (hsucc : ∀ x : M, E x (omega hZF) → Realize E φ (extend x params) →
      Realize E φ (extend (succ hZF x) params)) :
    ∀ x : M, E x (omega hZF) → Realize E φ (extend x params) := by
  obtain ⟨S, hS⟩ := hZF.separation n φ params (omega hZF)
  have hSind : IsInductive E S := by
    apply (isInductive_iff hZF S).mpr
    refine ⟨(hS _).mpr ⟨empty_mem_omega hZF, hzero⟩, ?_⟩
    intro x hx
    have hx' := (hS x).mp hx
    exact (hS _).mpr ⟨succ_mem_omega hZF hx'.1, hsucc x hx'.1 hx'.2⟩
  intro x hx
  exact ((hS x).mp (omega_subset_inductive hZF hSind x hx)).2

theorem natural_isOrdinal (hZF : ZFModel E) {x : M} (hx : E x (omega hZF)) :
    IsOrdinal E x := by
  have h := omega_induction hZF ordinalFormula Fin.elim0
    ((realize_ordinalFormula E _).mpr (isOrdinal_empty hZF))
    (fun x _ hx => (realize_ordinalFormula E _).mpr
      (isOrdinal_succ hZF ((realize_ordinalFormula E _).mp hx)))
  exact (realize_ordinalFormula E _).mp (h x hx)

theorem omega_transitive (hZF : ZFModel E) : Transitive E (omega hZF) := by
  let params : Fin 1 → M := fun _ => omega hZF
  have h := omega_induction hZF subsetFormula params
    (show Realize E subsetFormula (extend (empty hZF) params) from
      (realize_subsetFormula E _).mpr (fun x hx => False.elim (mem_empty hZF x hx)))
    (fun x hx hsub => by
      apply (realize_subsetFormula E _).mpr
      intro y hy
      rcases (mem_succ hZF y x).mp hy with hy | hy
      · exact (realize_subsetFormula E _).mp hsub y hy
      · exact hy.symm ▸ hx)
  intro x hx
  exact (realize_subsetFormula E _).mp (h x hx)

theorem omega_isOrdinal (hZF : ZFModel E) : IsOrdinal E (omega hZF) := by
  refine ⟨omega_transitive hZF, ?_, ?_⟩
  · intro x hx
    exact (natural_isOrdinal hZF hx).1
  · intro x hx y hy
    exact ordinal_trichotomy hZF (natural_isOrdinal hZF hx) (natural_isOrdinal hZF hy)

def naturalCasesFormula : Formula 1 :=
  (emptyAt 0).or (successorAt 1 0).exists_

theorem realize_naturalCasesFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E naturalCasesFormula env ↔
      IsEmpty E (env 0) ∨ ∃ y : M, IsSuccessor E (env 0) y := by
  simp only [naturalCasesFormula, realize_or, realize_emptyAt, realize_exists,
    realize_successorAt]
  rfl

/-- Every internal natural is zero or an actual internal successor. The
predecessor belongs to omega by its transitivity. -/
theorem natural_eq_empty_or_succ (hZF : ZFModel E) {x : M}
    (hx : E x (omega hZF)) :
    x = empty hZF ∨ ∃ y : M, E y (omega hZF) ∧ x = succ hZF y := by
  have h := omega_induction hZF naturalCasesFormula Fin.elim0
    ((realize_naturalCasesFormula E _).mpr (Or.inl (mem_empty hZF)))
    (fun y _ _ => (realize_naturalCasesFormula E _).mpr
      (Or.inr ⟨y, fun z => mem_succ hZF z y⟩))
  rcases (realize_naturalCasesFormula E _).mp (h x hx) with he | ⟨y, hy⟩
  · exact Or.inl (empty_unique hZF he)
  · have hxy := (isSuccessor_iff hZF x y).mp hy
    refine Or.inr ⟨y, ?_, hxy⟩
    apply omega_transitive hZF x hx y
    rw [hxy]
    exact (mem_succ hZF y y).mpr (Or.inr rfl)

end Boffa.InternalOmega
