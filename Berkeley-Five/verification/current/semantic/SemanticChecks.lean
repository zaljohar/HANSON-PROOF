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

/-- Lengths are members of the model's omega. Recursion produces a model set. -/
example (hz : ZFModel E) (f A : M) :
    IsFiniteSequence E f A ↔ ∃ n : M, E n (omega hz) ∧ IsFunction E f n A :=
  finiteSequence_iff hz f A

example (hz : ZFModel E) {I : M} (hI : IsOrdinal E I) {n : ℕ}
    (p : Formula (n + 3)) (params : Fin n → M)
    (h : ∀ i : M, E i I → ∀ g : M, IsFunctionOn E g i → ∃! y : M, Step E p params i g y) :
    ∃! f : M, IsFunctionOn E f I ∧ Recurrence E p params I f :=
  InternalTransfiniteRecursion.exists_unique_recursion hz hI p params h

end Boffa.SemanticChecks

namespace FrozenBerkeley
open Boffa MembershipLanguage InternalOmega InternalCardinals InternalOrdinals
  InternalFunctionFormulas
example {W : Type} {E : W → W → Prop} (hz : ZFModel E) (a : Fin 1 → W) :
    Realize E Berkeley.berkeleyFormula a ↔
      IsCardinal E (a 0) ∧ E (omega hz) (a 0) ∧
      ∀ T, InternalOrdinals.Transitive E T → E (a 0) T → ∀ ξ, E ξ (a 0) →
        ∃ ρ e, E ξ ρ ∧ E ρ (a 0) ∧ IsFunction E e T T ∧ ¬ Rel E e ρ ρ ∧
          (∀ x, E x ρ → Rel E e x x) ∧ Berkeley.Elementary E T e :=
  Berkeley.berkeley_spec hz a

example : Berkeley.ConTwo ↔
    ∃ (W : Type) (_ : Countable W) (E : W → W → Prop) (hz : ZFModel E) (δ Δ : W),
      E δ Δ ∧ Berkeley.IsBerkeley E hz δ ∧ Berkeley.IsBerkeley E hz Δ :=
  Berkeley.conTwo_iff
example : Berkeley.Construction := Berkeley.construction

example : RelationalLogic.Consistent Berkeley.theoryTwo →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E),
      ZFModel E ∧ ∃ x c p, ScottCardinals.Scott E x c ∧ IsPowerset E x p ∧
        ScottCardinals.Scott E p (j.toEquiv c) := Berkeley.main

example : RelationalLogic.Consistent Berkeley.theoryTwo →
    RelationalLogic.Consistent BoffaTheory.theory := Berkeley.consistency
end FrozenBerkeley
