import Boffa.ForcingSemantics
import Boffa.FormulaOperations

/-!
# Forcing and the concrete syntax operations

Capture-avoiding renaming commutes with the recursively defined forcing
relation. The classical encoding of conjunction forces both conjuncts at
the original condition; its forward implication uses density stability.
The biconditional has the two extension-wise implication clauses.

These results use only the explicit atomic forcing laws. They do not assume
generic quotient truth, countability of names, or existence of a generic
filter. No direct disjunction law is asserted: forcing a disjunction need
not force one disjunct at the original condition.
-/

namespace Boffa.ForcingSemantics

open MembershipLanguage

universe u v
variable {P : Type u} {Name : Type v} [Preorder P]

/-- Renaming free variables changes the forcing valuation by the same map. -/
theorem forces_rename (F : AtomicForcing P Name) {p : P} {n m : ℕ}
    (a : Formula n) (f : Fin n → Fin m) (env : Fin m → Name) :
    Forces F p (a.rename f) env ↔ Forces F p a (fun i => env (f i)) := by
  induction a generalizing m p with
  | falsum => exact Iff.rfl
  | equal i j => exact Iff.rfl
  | member i j => exact Iff.rfl
  | implies a b iha ihb =>
      constructor
      · intro h q hqp hqa
        exact (ihb (p := q) f env).mp (h q hqp ((iha (p := q) f env).mpr hqa))
      · intro h q hqp hqa
        exact (ihb (p := q) f env).mpr (h q hqp ((iha (p := q) f env).mp hqa))
  | all a ih =>
      constructor
      · intro h x
        have hx := (ih (p := p) (liftRename f) (extend x env)).mp (h x)
        simpa only [extend_liftRename] using hx
      · intro h x
        apply (ih (p := p) (liftRename f) (extend x env)).mpr
        simpa only [extend_liftRename] using h x

/-- The classical conjunction encoding forces both conjuncts at the same
condition. Density stability is needed for the forward implication. -/
theorem forces_and (F : AtomicForcing P Name) {n : ℕ}
    (a b : Formula n) (env : Fin n → Name) (p : P) :
    Forces F p (a.and b) env ↔ Forces F p a env ∧ Forces F p b env := by
  classical
  constructor
  · intro h
    constructor
    · by_contra hnot
      obtain ⟨q, hqp, hqneg⟩ := (not_forces_iff F a env p).mp hnot
      apply h q hqp
      intro r hrq hra
      exact False.elim (hqneg r hrq hra)
    · by_contra hnot
      obtain ⟨q, hqp, hqneg⟩ := (not_forces_iff F b env p).mp hnot
      apply h q hqp
      intro r hrq _
      exact forces_mono F hrq b.neg env hqneg
  · rintro ⟨ha, hb⟩ q hqp himp
    exact forces_not_neg F b env (forces_mono F hqp b env hb)
      (himp q le_rfl (forces_mono F hqp a env ha))

/-- Forcing a biconditional means both implications hold below the original
condition. This is stronger than comparing only the two forcing statements
at that single condition. -/
theorem forces_iff (F : AtomicForcing P Name) {n : ℕ}
    (a b : Formula n) (env : Fin n → Name) (p : P) :
    Forces F p (a.iff b) env ↔
      (∀ q, q ≤ p → Forces F q a env → Forces F q b env) ∧
      (∀ q, q ≤ p → Forces F q b env → Forces F q a env) :=
  forces_and F (a.implies b) (b.implies a) env p

end Boffa.ForcingSemantics
