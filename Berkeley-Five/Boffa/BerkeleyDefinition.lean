import Boffa.InternalFormulaCompilation
import Boffa.InternalCardinals

/-! Berkeley cardinals in a possibly externally ill-founded membership structure.
All objects, including the elementary map, program codes, and tuples used to
test elementarity, live in the ground model. -/

namespace Berkeley

open Boffa Boffa.MembershipLanguage Boffa.InternalFunctionFormulas
  Boffa.InternalOmega Boffa.InternalOrdinals Boffa.InternalCardinals
  Boffa.InternalSetSatisfaction Boffa.InternalFormulaCodes

universe u
variable {M : Type u}

/-- Preservation and reflection of the ground model's satisfaction relation
on every program and every pair of pointwise related finite valuations. -/
def Elementary (E : M → M → Prop) (T e : M) : Prop :=
  ∀ p s t d, IsCode E p → IsNatural E d → IsFunction E s d T → IsFunction E t d T →
    (∀ i x y, Rel E s i x → Rel E t i y → Rel E e x y) →
    (Sat E T p s ↔ Sat E T p t)

/-- The critical point is an ordinal because it belongs to the ordinal δ. -/
def IsBerkeley (E : M → M → Prop) (hz : ZFModel E) (δ : M) : Prop :=
  IsCardinal E δ ∧ E (omega hz) δ ∧
  ∀ T, Transitive E T → E δ T → ∀ ξ, E ξ δ →
    ∃ ρ e, E ξ ρ ∧ E ρ δ ∧ IsFunction E e T T ∧ ¬ Rel E e ρ ρ ∧
      (∀ x, E x ρ → Rel E e x x) ∧ Elementary E T e

end Berkeley
