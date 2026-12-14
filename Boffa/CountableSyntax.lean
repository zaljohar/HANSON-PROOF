import Boffa.MembershipLanguage
import Mathlib.Tactic.DeriveCountable
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Countable.Basic

/-!
# Countability of the actual external membership syntax

The formula grammar is finitely generated over finite variable indices. Its
countability is proved by a derived injective natural-number encoding, not
assumed. Finite valuations over a countable name carrier then yield countably
many decision and universal-witness requirements.

This concerns the external standard syntax, not nonstandard internal codes.
-/

namespace Boffa.MembershipLanguage

deriving instance Countable for Formula

universe u

/-- A formula together with a finite valuation of its free names. -/
abbrev FormulaInstance (Name : Type u) := Σ n : ℕ, Formula n × (Fin n → Name)

/-- A quantified body together with the valuation of its unbound names. -/
abbrev UniversalInstance (Name : Type u) := Σ n : ℕ, Formula (n + 1) × (Fin n → Name)

instance {Name : Type u} [Countable Name] : Countable (FormulaInstance Name) := by
  unfold FormulaInstance
  infer_instance

instance {Name : Type u} [Countable Name] : Countable (UniversalInstance Name) := by
  unfold UniversalInstance
  infer_instance

end Boffa.MembershipLanguage
