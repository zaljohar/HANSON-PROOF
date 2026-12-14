import Boffa.InternalSets

/-!
# Internal ordinals and definable least elements

An ordinal here is a transitive ground object, with transitive members and
membership linear on its members. Foundation applies to an actual nonempty
ground subset to give a least element; linearity makes it unique. For a
standard first-order predicate, Separation constructs that subset, so the
least-element conclusion applies even when the ordinal is externally
ill-founded or nonstandard.

No external well-foundedness or minimum principle for arbitrary external
subsets is asserted. Concrete pure-membership formulas express ordinalhood
and the minimum of any specified standard predicate.
-/

namespace Boffa.InternalOrdinals

open MembershipLanguage InternalSets

universe u
variable {M : Type u} {E : M → M → Prop}

def Transitive (E : M → M → Prop) (A : M) : Prop :=
  ∀ x : M, E x A → Subset E x A

/-- The usual transitive-set-of-transitive-sets characterization, with
membership linearity made explicit. All quantifiers range internally. -/
def IsOrdinal (E : M → M → Prop) (A : M) : Prop :=
  Transitive E A ∧ (∀ x : M, E x A → Transitive E x) ∧
    ∀ x : M, E x A → ∀ y : M, E y A → E x y ∨ x = y ∨ E y x

theorem isOrdinal_of_mem {I x : M} (hI : IsOrdinal E I) (hx : E x I) :
    IsOrdinal E x := by
  refine ⟨hI.2.1 x hx, ?_, ?_⟩
  · intro y hy
    exact hI.2.1 y (hI.1 x hx y hy)
  · intro y hy z hz
    exact hI.2.2 y (hI.1 x hx y hy) z (hI.1 x hx z hz)

theorem transitive_empty (hZF : ZFModel E) : Transitive E (empty hZF) := by
  intro x hx
  exact False.elim (mem_empty hZF x hx)

theorem isOrdinal_empty (hZF : ZFModel E) : IsOrdinal E (empty hZF) := by
  refine ⟨transitive_empty hZF, ?_, ?_⟩
  · intro x hx
    exact False.elim (mem_empty hZF x hx)
  · intro x hx
    exact False.elim (mem_empty hZF x hx)

theorem transitive_succ (hZF : ZFModel E) {A : M} (hA : Transitive E A) :
    Transitive E (succ hZF A) := by
  intro x hx y hy
  rcases (mem_succ hZF x A).mp hx with hx | hx
  · exact (mem_succ hZF y A).mpr (Or.inl (hA x hx y hy))
  · subst x
    exact (mem_succ hZF y A).mpr (Or.inl hy)

theorem isOrdinal_succ (hZF : ZFModel E) {A : M} (hA : IsOrdinal E A) :
    IsOrdinal E (succ hZF A) := by
  refine ⟨transitive_succ hZF hA.1, ?_, ?_⟩
  · intro x hx
    rcases (mem_succ hZF x A).mp hx with hx | hx
    · exact hA.2.1 x hx
    · subst x
      exact hA.1
  · intro x hx y hy
    rcases (mem_succ hZF x A).mp hx with hx | hx
    · rcases (mem_succ hZF y A).mp hy with hy | hy
      · exact hA.2.2 x hx y hy
      · subst y
        exact Or.inl hx
    · subst x
      rcases (mem_succ hZF y A).mp hy with hy | hy
      · exact Or.inr (Or.inr hy)
      · subst y
        exact Or.inr (Or.inl rfl)

/-- Two elements of an actual ordinal subset cannot both have no smaller
member of that subset unless they are equal. -/
theorem least_unique {I S i j : M} (hI : IsOrdinal E I) (hS : Subset E S I)
    (hi : E i S) (hj : E j S)
    (hmin_i : ∀ x : M, E x S → ¬ E x i)
    (hmin_j : ∀ x : M, E x S → ¬ E x j) : i = j := by
  rcases hI.2.2 i (hS i hi) j (hS j hj) with hij | hij | hji
  · exact False.elim (hmin_j i hi hij)
  · exact hij
  · exact False.elim (hmin_i j hj hji)

/-- Foundation applies to the supplied ground set S. It does not require
membership on the external carrier to be a well-founded relation. -/
theorem least_in_subset (hZF : ZFModel E) {I S : M}
    (hI : IsOrdinal E I) (hS : Subset E S I) (hne : ∃ i : M, E i S) :
    ∃! i : M, E i S ∧ ∀ j : M, E j S → ¬ E j i := by
  obtain ⟨i, hi, hmin⟩ := hZF.foundation S hne
  have hleast : ∀ j : M, E j S → ¬ E j i := by
    intro j hj hji
    exact hmin j hji hj
  refine ⟨i, ⟨hi, hleast⟩, ?_⟩
  intro j hj
  exact least_unique hI hS hj.1 hi hj.2 hleast

/-- Linearity upgrades the no-predecessor description to the ordinary
least-element comparison with every member of S. -/
theorem least_comparison {I S i : M} (hI : IsOrdinal E I) (hS : Subset E S I)
    (hi : E i S) (hmin : ∀ j : M, E j S → ¬ E j i)
    (j : M) (hj : E j S) : i = j ∨ E i j := by
  rcases hI.2.2 i (hS i hi) j (hS j hj) with hij | hij | hji
  · exact Or.inr hij
  · exact Or.inl hij
  · exact False.elim (hmin j hj hji)

/-- Separation constructs the predicate's actual ground extension inside
I, after which Foundation and ordinal linearity give its unique minimum.
The ordinal may be internally nonstandard or externally ill-founded. -/
theorem definable_min (hZF : ZFModel E) (I : M) (hI : IsOrdinal E I)
    {n : ℕ} (φ : Formula (n + 1)) (env : Fin n → M)
    (hne : ∃ i : M, E i I ∧ Realize E φ (extend i env)) :
    ∃! i : M, E i I ∧ Realize E φ (extend i env) ∧
      ∀ j : M, E j I → Realize E φ (extend j env) → ¬ E j i := by
  obtain ⟨S, hS⟩ := hZF.separation n φ env I
  have hsub : Subset E S I := fun x hx => ((hS x).mp hx).1
  have hnonempty : ∃ i : M, E i S := by
    obtain ⟨i, hi, hφ⟩ := hne
    exact ⟨i, (hS i).mpr ⟨hi, hφ⟩⟩
  obtain ⟨i, hi, huniq⟩ := least_in_subset hZF hI hsub hnonempty
  refine ⟨i, ?_, ?_⟩
  · have hi' := (hS i).mp hi.1
    exact ⟨hi'.1, hi'.2, fun j hj hφ => hi.2 j ((hS j).mpr ⟨hj, hφ⟩)⟩
  · intro j hj
    apply huniq j
    refine ⟨(hS j).mpr ⟨hj.1, hj.2.1⟩, ?_⟩
    intro x hx
    have hx' := (hS x).mp hx
    exact hj.2.2 x hx'.1 hx'.2

/-- Slot `[A]`: A is transitive according to the same membership. -/
def transitiveFormula : Formula 1 :=
  .all ((Formula.member 0 1).implies
    (.all ((Formula.member 0 1).implies (Formula.member 0 2))))

@[simp]
theorem realize_transitiveFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E transitiveFormula env ↔ Transitive E (env 0) := by
  rfl

def transitiveAt {n : ℕ} (i : Fin n) : Formula n :=
  transitiveFormula.rename (fun _ => i)

@[simp]
theorem realize_transitiveAt (E : M → M → Prop) {n : ℕ}
    (i : Fin n) (env : Fin n → M) :
    Realize E (transitiveAt i) env ↔ Transitive E (env i) :=
  (realize_rename E transitiveFormula (fun _ => i) env).trans
    (realize_transitiveFormula E (fun _ => env i))

/-- Slot `[A]`: transitivity, transitivity of every member, and linearity
of membership on A, all in the existing pure first-order syntax. -/
def ordinalFormula : Formula 1 :=
  transitiveFormula.and
    ((Formula.all ((Formula.member 0 1).implies (transitiveAt 0))).and
      (.all ((Formula.member 0 1).implies
        (.all ((Formula.member 0 2).implies
          ((Formula.member 1 0).or ((Formula.equal 1 0).or (Formula.member 0 1))))))))

@[simp]
theorem realize_ordinalFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E ordinalFormula env ↔ IsOrdinal E (env 0) := by
  simp only [ordinalFormula, realize_and, realize_transitiveFormula,
    Realize, realize_transitiveAt, realize_or, IsOrdinal]
  rfl

/-- In `[candidate,bound,parameters]`, omit the bound from the predicate's
valuation while retaining its candidate at position zero. -/
def minimumCandidateVars {n : ℕ} : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i => i.succ.succ)

/-- In `[test,candidate,bound,parameters]`, use the test object as the
predicate argument and retain only the original parameter tail. -/
def minimumTestVars {n : ℕ} : Fin (n + 1) → Fin (n + 3) :=
  Fin.cases 0 (fun i => i.succ.succ.succ)

theorem minimumCandidate_valuation {n : ℕ} (i I : M) (env : Fin n → M) :
    (fun j => extend i (extend I env) (minimumCandidateVars j)) = extend i env := by
  funext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro k
    rfl

theorem minimumTest_valuation {n : ℕ} (j i I : M) (env : Fin n → M) :
    (fun k => extend j (extend i (extend I env)) (minimumTestVars k)) = extend j env := by
  funext k
  refine Fin.cases ?_ ?_ k
  · rfl
  · intro l
    rfl

/-- Free slots are `[candidate,bound,parameters]`. The candidate belongs
to the bound, satisfies φ, and no smaller member of the bound satisfies φ. -/
def minimumFormula {n : ℕ} (φ : Formula (n + 1)) : Formula (n + 2) :=
  (Formula.member 0 1).and
    ((φ.rename minimumCandidateVars).and
      (.all ((Formula.member 0 2).implies
        ((φ.rename minimumTestVars).implies (Formula.member (n := n + 3) 0 1).neg))))

@[simp]
theorem realize_minimumFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 1)) (i I : M) (env : Fin n → M) :
    Realize E (minimumFormula φ) (extend i (extend I env)) ↔
      E i I ∧ Realize E φ (extend i env) ∧
        ∀ j : M, E j I → Realize E φ (extend j env) → ¬ E j i := by
  simp only [minimumFormula, realize_and, realize_rename,
    minimumCandidate_valuation, Realize, minimumTest_valuation, realize_neg]
  rfl

/-- The concrete minimum formula itself has a unique satisfying witness,
so it can be used directly in an internal Replacement instance. -/
theorem exists_unique_minimumFormula (hZF : ZFModel E) (I : M) (hI : IsOrdinal E I)
    {n : ℕ} (φ : Formula (n + 1)) (env : Fin n → M)
    (hne : ∃ i : M, E i I ∧ Realize E φ (extend i env)) :
    ∃! i : M, Realize E (minimumFormula φ) (extend i (extend I env)) := by
  obtain ⟨i, hi, huniq⟩ := definable_min hZF I hI φ env hne
  refine ⟨i, (realize_minimumFormula E φ i I env).mpr hi, ?_⟩
  intro j hj
  exact huniq j ((realize_minimumFormula E φ j I env).mp hj)

end Boffa.InternalOrdinals
