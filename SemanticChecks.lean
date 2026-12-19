import Boffa

/-! Frozen semantic interfaces used by the checkpoint audit. -/

namespace Boffa.SemanticChecks

open MembershipLanguage
open InternalFunctionFormulas InternalFiniteSequences InternalOmega
open InternalOrdinals InternalUnboundedFunctions InternalBoundedRecursion

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Pure formulas see only the designated membership relation. -/
theorem language_independence (D D' : Bool → M → M → Prop) (c : ℕ → M)
    (h : ∀ x y, D false x y ↔ D' false x y) {n : ℕ}
    (p : MembershipLanguage.Formula n) (a : Fin n → M) :
    RelationalLogic.Realize D c (RelationalLogic.pure false p) a ↔
      RelationalLogic.Realize D' c (RelationalLogic.pure false p) a := by
  have hm : D false = D' false := funext fun x => funext fun y => propext (h x y)
  rw [RelationalLogic.pure_spec, RelationalLogic.pure_spec, hm]

example (D : Bool → M → M → Prop) (c : ℕ → M) :
    (∀ p ∈ BoffaTheory.theory, RelationalLogic.Holds D c p) ↔
      ZFModel (D false) ∧ ∃ j : MembershipIso (D false) (D false),
        BoffaTheory.expand (D false) j = D ∧
          ∃ x k p, ScottCardinals.Scott (D false) x k ∧ IsPowerset (D false) x p ∧
            ScottCardinals.Scott (D false) p (j.toEquiv k) :=
  BoffaTheory.models D c

/-- Every standard pure instance with arbitrary finite parameters is covered. -/
example (hz : ZFModel E) (n : ℕ) (p : Formula (n + 1)) (env : Fin n → M) (a : M) :
    ∃ b : M, ∀ x : M, E x b ↔ E x a ∧ Realize E p (extend x env) :=
  hz.separation n p env a

example (hz : ZFModel E) (n : ℕ) (p : Formula ((n + 1) + 1))
    (env : Fin n → M) (a : M)
    (h : ∀ x : M, E x a → ∃! y : M, Realize E p (extend x (extend y env))) :
    ∃ b : M, ∀ y : M, E y b ↔ ∃ x : M, E x a ∧ Realize E p (extend x (extend y env)) :=
  hz.replacement n p env a h

example (D : Bool → M → M → Prop) (c : ℕ → M)
    (h : ∀ p ∈ BoffaTheory.theory, RelationalLogic.Holds D c p) :
    ∃ x f : M, ¬ ∃ d : M, ∀ a,
      D false a d ↔ D false a x ∧ RelationalLogic.Realize D c BoffaTheory.diagonalFormula
        (InternalFunctions.params2 a f) :=
  BoffaTheory.model_diagonal_separation_fails D c h

example : BoffaTheory.CountableZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E),
      ZFModel E ∧ ∃ x k p, ScottCardinals.Scott E x k ∧ IsPowerset E x p ∧
        ScottCardinals.Scott E p (j.toEquiv k) :=
  BoffaTheory.countableShift_of_countableZF

/-- Lengths are members of the model's omega. Recursion produces a model set. -/
example (hz : ZFModel E) (f A : M) :
    IsFiniteSequence E f A ↔ ∃ n : M, E n (omega hz) ∧ IsFunction E f n A :=
  finiteSequence_iff hz f A

example (hz : ZFModel E) {I : M} (hI : IsOrdinal E I) {n : ℕ}
    (p : Formula (n + 3)) (params : Fin n → M)
    (h : ∀ i : M, E i I → ∀ g : M, IsFunctionOn E g i → ∃! y : M, Step E p params i g y) :
    ∃! f : M, IsFunctionOn E f I ∧ Recurrence E p params I f :=
  InternalTransfiniteRecursion.exists_unique_recursion hz hI p params h

/-- The implication is about nonderivability in the two explicit theories. -/
example : RelationalLogic.Consistent (BoffaTheory.zf ()) →
    RelationalLogic.Consistent BoffaTheory.theory :=
  BoffaTheory.conBoffa_of_conZF

example : RelationalLogic.Consistent BoffaTheory.theory →
    RelationalLogic.Consistent (BoffaTheory.zf ()) :=
  BoffaTheory.conZF_of_conBoffa

#print axioms BoffaTheory.conBoffa_of_conZF
#print axioms BoffaTheory.conZF_of_conBoffa
#print axioms BoffaTheory.countableShift_of_countableZF
#print axioms BoffaTheory.model_diagonal_separation_fails

example (D : Bool → M → M → Prop) (c : ℕ → M) :
    RelationalLogic.Holds D c BoffaTheory.diagonalSeparation ↔
      ∀ x f : M, ∃ d : M, ∀ a,
        D false a d ↔ D false a x ∧ RelationalLogic.Realize D c
          BoffaTheory.diagonalFormula (InternalFunctions.params2 a f) :=
  BoffaTheory.diagonalSeparation_spec D c

example : RelationalLogic.Provable BoffaTheory.theory BoffaTheory.diagonalSeparation.neg :=
  BoffaTheory.provable_not_diagonalSeparation

#print axioms BoffaTheory.provable_not_diagonalSeparation

/-- One internal domain defeats every formula and every finite parameter tuple. -/
example (hz : ZFModel E) (j : MembershipIso E E) (hshift : ScottCardinals.ShiftModel E j) :
    ∃ x : M, ∀ (n : ℕ) (graph : Formula ((n + 1) + 1)) (env : Fin n → M),
      ¬ (∀ a : M, E a x → ∀ b : M,
        Realize E graph (extend a (extend b env)) ↔ j.toEquiv a = b) :=
  BoffaTheory.exists_graph_undefinability_domain hz j hshift

#print axioms BoffaTheory.exists_graph_undefinability_domain
#print axioms BoffaTheory.exists_unrepresented_graph_restriction

/-- The strict comparison uses only injections coded by sets of the same model. -/
example (hz : ZFModel E) (a : M) :
    (∃ f, IsInjection E f a (InternalSets.power hz a)) ∧
    ¬ (∃ f, IsInjection E f (InternalSets.power hz a) a) :=
  ScottCardinals.strictlySmaller_power hz a

#print axioms ScottCardinals.exists_strict_scott_orbit
#print axioms BoffaTheory.countable_scott_orbit_of_conZF

/-- The integer orbit has power-set steps even at negative indices. -/
example (hz : ZFModel E) (j : MembershipIso E E) (hshift : ScottCardinals.ShiftModel E j) :
    ∃ x c : ℤ → M,
      (∀ n, ScottCardinals.Scott E (x n) (c n) ∧
        ScottCardinals.Scott E (InternalSets.power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n →
        (InternalCardinals.Injects E (x m) (x n) ∧ ¬ InternalCardinals.Injects E (x n) (x m)) ∧
        c m ≠ c n) :=
  ScottCardinals.exists_bi_infinite_scott_orbit hz j hshift

#print axioms ScottCardinals.exists_bi_infinite_scott_orbit
#print axioms BoffaTheory.countable_bi_infinite_scott_orbit_of_conZF

end Boffa.SemanticChecks
