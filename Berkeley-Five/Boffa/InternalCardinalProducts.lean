import Boffa.InternalCardinals
import Boffa.InternalProductInjections

/-!
# First-order cardinal-product predicates

The internal product and square-injection predicates are expressed in the
pure membership syntax, including their actual ground graph witnesses.
They can therefore be used in Separation and definable-minimum arguments.
-/

namespace Boffa.InternalCardinalProducts

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalCardinals InternalProductInjections InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

def IsProduct (E : M → M → Prop) (P A B : M) : Prop :=
  ∀ z : M, E z P ↔ ∃ x : M, E x A ∧ ∃ y : M, E y B ∧ IsOrderedPair E z x y

def productFormula : Formula 3 :=
  .all ((Formula.member 0 1).iff (productMemberFormula.rename (ternaryVars 0 2 3)))

@[simp]
theorem realize_productFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E productFormula env ↔ IsProduct E (env 0) (env 1) (env 2) := by
  simp only [productFormula, Realize, realize_iff, realize_rename,
    realize_productMemberFormula, IsProduct]
  rfl

def productAt {n : ℕ} (P A B : Fin n) : Formula n :=
  productFormula.rename (ternaryVars P A B)

@[simp]
theorem realize_productAt (E : M → M → Prop) {n : ℕ}
    (P A B : Fin n) (env : Fin n → M) :
    Realize E (productAt P A B) env ↔ IsProduct E (env P) (env A) (env B) := by
  simp only [productAt, realize_rename, realize_productFormula]
  rfl

theorem isProduct_product (hZF : ZFModel E) (A B : M) :
    IsProduct E (product hZF A B) A B := by
  intro z
  rw [mem_product hZF]
  constructor
  · rintro ⟨x, hx, y, hy, hz⟩
    exact ⟨x, hx, y, hy, (isOrderedPair_iff hZF z x y).mpr hz⟩
  · rintro ⟨x, hx, y, hy, hz⟩
    exact ⟨x, hx, y, hy, (isOrderedPair_iff hZF z x y).mp hz⟩

theorem isProduct_unique (hZF : ZFModel E) {P Q A B : M}
    (hP : IsProduct E P A B) (hQ : IsProduct E Q A B) : P = Q := by
  apply hZF.extensionality
  intro z
  exact (hP z).trans (hQ z).symm

theorem isProduct_iff_eq (hZF : ZFModel E) (P A B : M) :
    IsProduct E P A B ↔ P = product hZF A B :=
  ⟨fun h => isProduct_unique hZF h (isProduct_product hZF A B),
    fun h => h.symm ▸ isProduct_product hZF A B⟩

def SquareInjects (E : M → M → Prop) (μ : M) : Prop :=
  ∃ P : M, IsProduct E P μ μ ∧ Injects E P μ

def squareFormula : Formula 1 := ((productAt 0 1 1).and (injectsAt 0 1)).exists_

@[simp]
theorem realize_squareFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E squareFormula env ↔ SquareInjects E (env 0) := by
  simp only [squareFormula, realize_exists, realize_and, realize_productAt,
    realize_injectsAt, SquareInjects]
  rfl

def squareAt {n : ℕ} (μ : Fin n) : Formula n := squareFormula.rename (unaryVars μ)

@[simp]
theorem realize_squareAt (E : M → M → Prop) {n : ℕ} (μ : Fin n) (env : Fin n → M) :
    Realize E (squareAt μ) env ↔ SquareInjects E (env μ) := by
  simp only [squareAt, realize_rename, realize_squareFormula]
  rfl

theorem squareInjects_iff (hZF : ZFModel E) (μ : M) :
    SquareInjects E μ ↔ Injects E (product hZF μ μ) μ := by
  constructor
  · rintro ⟨P, hP, h⟩
    exact (isProduct_iff_eq hZF P μ μ).mp hP ▸ h
  · intro h
    exact ⟨product hZF μ μ, isProduct_product hZF μ μ, h⟩

theorem injects_product (hZF : ZFModel E) {A B C D : M}
    (hAC : Injects E A C) (hBD : Injects E B D) :
    Injects E (product hZF A B) (product hZF C D) := by
  obtain ⟨f, hf⟩ := hAC
  obtain ⟨g, hg⟩ := hBD
  exact ⟨productMap hZF f g A B C D, productMap_injection hZF hf hg⟩

/-- Square injections transport across actual injections in both
directions; no Schroeder-Bernstein theorem is needed for this implication. -/
theorem squareInjects_of_mutual (hZF : ZFModel E) {A B : M}
    (hAB : Injects E A B) (hBA : Injects E B A) (hB : SquareInjects E B) :
    SquareInjects E A := by
  apply (squareInjects_iff hZF A).mpr
  exact injects_trans hZF (injects_product hZF hAB hAB)
    (injects_trans hZF ((squareInjects_iff hZF B).mp hB) hBA)

end Boffa.InternalCardinalProducts
