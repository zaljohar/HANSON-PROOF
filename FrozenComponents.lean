import Boffa
namespace Boffa.LemmaTwo
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalTupleTransport InternalChoice InternalRankReservoir
  InternalFullNameDecisions GenericQuotient InternalCopiedGraph InternalCopiedTuples
  InternalNoNewSubsets InternalSupportCondition InternalSupportComparison
  InternalDisplacement InternalConstructibleClass InternalWellOrdering
  InternalRelationOperations InternalFunctionRestrictions InternalRowIndexFootprint

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
local notation "EQ" => relation (atomic hZF hAC I) G hG.filter
local notation "j" => embedding hZF hAC I G hG

/-- Manuscript Lemma 2 for any color-defined domain in the rank reservoir. -/
example [Countable M] {R B L U : M}
    (hB : IsRelation E B I L) (hui : Subset E U I) (hud : Subset E U (reservoir hZF))
    (hcolor : ColorDomain E I B U)
    {Z} (hz : InHierarchy EQ (copiedGraph hZF hAC I G hG R B L) Z) :
    ∃ Y c : M, Subset E Y (finiteSequences hZF U) ∧
      (∀ u, IsFiniteSequence E u U → ∀ v,
        Rel EQ (tupleCopy hZF hAC I G hG U) (j u) v → (E u Y ↔ EQ v Z)) ∧
      IsFiniteSequence E c I ∧
      ∀ g : M, Automorphism E I R B g →
        (∀ a x, Rel E c a x → Rel E g x x) → tupleImage hZF U g Y = Y := by
  exact ground_pullback_finite_support hZF hAC I G hG hB hui hud hcolor hz
end Boffa.LemmaTwo
namespace Boffa.ScottCardinals
open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalWellOrdering InternalCardinals InternalCantorBernstein
  BackAndForth MembershipUltraproduct
universe u
variable {M : Type u} {E : M → M → Prop}
example [Countable M] (hz : ZFModel E) {n : ℕ} (a b : Fin n → M)
    (ht : Same E a b) (φ : Formula (n+1)) {X Y f g : M}
    (hx : Realize E φ (extend X a))
    (hy : ∀ z, Realize E φ (extend z b) ↔ z = Y)
    (hf : IsInjection E f Y (power hz X))
    (hg : IsFunction E g Y (power hz X))
    (onto : ∀ y, E y (power hz X) → ∃ x, Rel E g x y) :
    ∃ (K : Type u) (_ : Countable K) (F : K → K → Prop) (i : M → K)
      (j : MembershipIso F F), ZFModel F ∧ Embeds E F i ∧
      (∀ k, j.toEquiv (i (a k)) = i (b k)) ∧ ShiftModel F j := by
  exact shift hz a b ht φ hx hy hf hg onto
end Boffa.ScottCardinals

namespace FrozenBoffaEndpoints

open Boffa

example : BoffaTheory.ConZF → BoffaTheory.ConBoffa :=
  BoffaTheory.conBoffa_of_conZF

example : BoffaTheory.ConBoffa → BoffaTheory.ConZF :=
  BoffaTheory.conZF_of_conBoffa

example : BoffaTheory.CountableZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop)
      (j : MembershipLanguage.MembershipIso E E),
      MembershipLanguage.ZFModel E ∧ ScottCardinals.ShiftModel E j :=
  BoffaTheory.countableShift_of_countableZF

example {M : Type} (D : Bool → M → M → Prop) (c : ℕ → M)
    (h : ∀ p ∈ BoffaTheory.theory, RelationalLogic.Holds D c p) :
    ∃ x f : M, ¬ ∃ d : M, ∀ a,
      D false a d ↔ D false a x ∧ RelationalLogic.Realize D c BoffaTheory.diagonalFormula
        (InternalFunctions.params2 a f) :=
  BoffaTheory.model_diagonal_separation_fails D c h

example : RelationalLogic.Provable
    (insert BoffaTheory.diagonalSeparation BoffaTheory.theory) .falsum :=
  BoffaTheory.diagonalSeparation_contradiction

example : RelationalLogic.Provable BoffaTheory.theory BoffaTheory.diagonalSeparation.neg :=
  BoffaTheory.provable_not_diagonalSeparation

example {M : Type u} {E : M → M → Prop} (hz : MembershipLanguage.ZFModel E)
    (j : MembershipLanguage.MembershipIso E E) (hshift : ScottCardinals.ShiftModel E j) :
    ∃ x : M, ¬ ∃ g : M, ∀ a : M, E a x → ∀ b : M,
      InternalFunctionFormulas.Rel E g a b ↔ j.toEquiv a = b :=
  BoffaTheory.exists_unrepresented_graph_restriction hz j hshift

example : BoffaTheory.ConZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop)
      (j : MembershipLanguage.MembershipIso E E) (hz : MembershipLanguage.ZFModel E) (x c : ℕ → M),
      (∀ n, ScottCardinals.Scott E (x n) (c n) ∧
        ScottCardinals.Scott E (InternalSets.power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n →
        (InternalCardinals.Injects E (x m) (x n) ∧ ¬ InternalCardinals.Injects E (x n) (x m)) ∧
        c m ≠ c n) :=
  BoffaTheory.countable_scott_orbit_of_conZF

example : BoffaTheory.ConZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop)
      (j : MembershipLanguage.MembershipIso E E) (hz : MembershipLanguage.ZFModel E) (x c : ℤ → M),
      (∀ n, ScottCardinals.Scott E (x n) (c n) ∧
        ScottCardinals.Scott E (InternalSets.power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n →
        (InternalCardinals.Injects E (x m) (x n) ∧ ¬ InternalCardinals.Injects E (x n) (x m)) ∧
        c m ≠ c n) :=
  BoffaTheory.countable_bi_infinite_scott_orbit_of_conZF

end FrozenBoffaEndpoints

namespace FrozenNFEndpoints

open Boffa MembershipLanguage

example : BoffaTheory.ConZF → RelationalLogic.Consistent NewFoundations.theory :=
  NewFoundations.conNF_of_conZF

example : BoffaTheory.ConZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop),
      (∀ a b : M, (∀ x, E x a ↔ E x b) → a = b) ∧
      ∀ (n : ℕ) (p : Formula (n + 1)), NewFoundations.Stratified p → ∀ a : Fin n → M,
        ∃ y : M, ∀ x : M, E x y ↔ Realize E p (extend x a) := by
  intro h
  obtain ⟨M, hM, E, c, hNF⟩ := NewFoundations.countable_model_of_conZF h
  exact ⟨M, hM, E, (NewFoundations.models c).mp hNF⟩

end FrozenNFEndpoints
