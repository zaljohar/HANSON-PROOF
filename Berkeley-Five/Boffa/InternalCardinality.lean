import Boffa.InternalCantorBernstein
import Boffa.InternalSuccessorCardinals
import Boffa.InternalForcingCardinals

/-!
# Exact internal cardinality and its successor

Cardinality is defined by an actual bijection with an initial ordinal.
Existence uses internal Choice and the proved internal Cantor--Bernstein
construction. Uniqueness and successor uniqueness follow from actual graph
comparisons. These definitions identify the cardinal parameter of a supplied
pair-closed reservoir rather than replacing it by a larger hull.
-/

namespace Boffa.InternalCardinality

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalWellOrdering InternalCardinals InternalChoice InternalCantorBernstein
  InternalSuccessorCardinals InternalForcingCardinals InternalPairClosedHull
  InternalOmega

universe u
variable {M : Type u} {E : M → M → Prop}

def IsCardinality (E : M → M → Prop) (μ A : M) : Prop :=
  IsCardinal E μ ∧ ∃ f : M, IsBijection E f μ A

def cardinalityFormula : Formula 2 :=
  (cardinalAt 0).and (bijectionAt 0 1 2).exists_

@[simp] theorem realize_cardinalityFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E cardinalityFormula env ↔ IsCardinality E (env 0) (env 1) := by
  simp only [cardinalityFormula, realize_and, realize_cardinalAt,
    realize_exists, realize_bijectionAt, IsCardinality]
  rfl

def cardinalityAt {n : ℕ} (μ A : Fin n) : Formula n :=
  cardinalityFormula.rename (binaryVars μ A)

@[simp] theorem realize_cardinalityAt (E : M → M → Prop) {n : ℕ}
    (μ A : Fin n) (env : Fin n → M) :
    Realize E (cardinalityAt μ A) env ↔ IsCardinality E (env μ) (env A) := by
  simp only [cardinalityAt, realize_rename, realize_cardinalityFormula]
  rfl

theorem isCardinality_of_mutual (hZF : ZFModel E) {μ A : M}
    (hμ : IsCardinal E μ) (hAμ : Injects E A μ) (hμA : Injects E μ A) :
    IsCardinality E μ A :=
  ⟨hμ, exists_bijection_of_mutual hZF hμA hAμ⟩

theorem cardinality_unique (hZF : ZFModel E) {μ ν A : M}
    (hμ : IsCardinality E μ A) (hν : IsCardinality E ν A) : μ = ν := by
  obtain ⟨f, hf⟩ := hμ.2
  obtain ⟨g, hg⟩ := hν.2
  exact InternalChoiceWellOrdering.cardinal_representation_unique hZF hμ.1 hν.1
    ⟨inverse hZF f μ A, (inverse_bijection hZF hf).1⟩ ⟨f, hf.1⟩
    ⟨inverse hZF g ν A, (inverse_bijection hZF hg).1⟩ ⟨g, hg.1⟩

theorem exists_unique_cardinality (hZF : ZFModel E) (hAC : Choice E) (A : M) :
    ∃! μ : M, IsCardinality E μ A := by
  obtain ⟨μ, f, hμ, hf⟩ := exists_cardinal_bijection hZF hAC A
  exact ⟨μ, ⟨hμ, f, hf⟩, fun ν hν => cardinality_unique hZF hν ⟨hμ, f, hf⟩⟩

noncomputable def cardinality (hZF : ZFModel E) (hAC : Choice E) (A : M) : M :=
  Classical.choose (exists_unique_cardinality hZF hAC A)

theorem isCardinality_cardinality (hZF : ZFModel E) (hAC : Choice E) (A : M) :
    IsCardinality E (cardinality hZF hAC A) A :=
  (Classical.choose_spec (exists_unique_cardinality hZF hAC A)).1

theorem isCardinality_iff_eq (hZF : ZFModel E) (hAC : Choice E) (μ A : M) :
    IsCardinality E μ A ↔ μ = cardinality hZF hAC A :=
  ⟨fun h => cardinality_unique hZF h (isCardinality_cardinality hZF hAC A),
    fun h => h.symm ▸ isCardinality_cardinality hZF hAC A⟩

def IsCardinalSuccessorOf (E : M → M → Prop) (κ A : M) : Prop :=
  ∃ μ : M, IsCardinality E μ A ∧ IsSuccessorCardinal E κ μ

def cardinalSuccessorFormula : Formula 2 :=
  ((cardinalityAt 0 2).and
    (successorCardinalFormula.rename (binaryVars 1 0))).exists_

@[simp] theorem realize_cardinalSuccessorFormula (E : M → M → Prop)
    (env : Fin 2 → M) :
    Realize E cardinalSuccessorFormula env ↔ IsCardinalSuccessorOf E (env 0) (env 1) := by
  simp only [cardinalSuccessorFormula, realize_exists, realize_and,
    realize_cardinalityAt, realize_rename, realize_successorCardinalFormula,
    IsCardinalSuccessorOf]
  rfl

theorem cardinalSuccessor_unique (hZF : ZFModel E) {κ ν A : M}
    (hκ : IsCardinalSuccessorOf E κ A) (hν : IsCardinalSuccessorOf E ν A) : κ = ν := by
  obtain ⟨μ, hμ, hκ⟩ := hκ
  obtain ⟨μ', hμ', hν⟩ := hν
  have heq := cardinality_unique hZF hμ hμ'
  subst μ'
  exact successorCardinal_unique hZF hκ hν

noncomputable def successorCardinality (hZF : ZFModel E) (hAC : Choice E) (A : M) : M :=
  hartogs hZF (cardinality hZF hAC A)

theorem successorCardinality_isSuccessor (hZF : ZFModel E) (hAC : Choice E) (A : M) :
    IsSuccessorCardinal E (successorCardinality hZF hAC A) (cardinality hZF hAC A) :=
  successorCardinal_of_hartogs hZF (isCardinality_cardinality hZF hAC A).1
    (isHartogs_hartogs hZF (cardinality hZF hAC A))

theorem isCardinalSuccessorOf_successorCardinality
    (hZF : ZFModel E) (hAC : Choice E) (A : M) :
    IsCardinalSuccessorOf E (successorCardinality hZF hAC A) A :=
  ⟨cardinality hZF hAC A, isCardinality_cardinality hZF hAC A,
    successorCardinality_isSuccessor hZF hAC A⟩

theorem isCardinalSuccessorOf_iff_eq (hZF : ZFModel E) (hAC : Choice E) (κ A : M) :
    IsCardinalSuccessorOf E κ A ↔ κ = successorCardinality hZF hAC A :=
  ⟨fun h => cardinalSuccessor_unique hZF h
      (isCardinalSuccessorOf_successorCardinality hZF hAC A),
    fun h => h.symm ▸ isCardinalSuccessorOf_successorCardinality hZF hAC A⟩

/-- The witnesses use the exact cardinality and successor of the specified
reservoir. No enlargement of that reservoir occurs in this theorem. -/
theorem exists_exact_witnesses_of_pairClosed (hZF : ZFModel E) (hAC : Choice E)
    {T : M} (hω : Subset E (omega hZF) T) (hpair : PairClosed E T) :
    ∃ s e : M, Witnesses hZF T (successorCardinality hZF hAC T)
      (cardinality hZF hAC T) s e := by
  obtain ⟨κ, μ, s, e, hw, hμT⟩ := exists_witnesses_of_pairClosed hZF hAC hω hpair
  have hμ : IsCardinality E μ T :=
    isCardinality_of_mutual hZF hw.1.1 ⟨e, hw.2.2.2⟩ hμT
  have hμeq := (isCardinality_iff_eq hZF hAC μ T).mp hμ
  have hκeq := (isCardinalSuccessorOf_iff_eq hZF hAC κ T).mp ⟨μ, hμ, hw.1⟩
  subst μ
  subst κ
  exact ⟨s, e, hw⟩

end Boffa.InternalCardinality
