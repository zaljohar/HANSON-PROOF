import Boffa.SymmetryComposition
import Boffa.FiberPermutations

/-!
# Protected coordinate displacement

This module applies the already constructed fiber permutations to a protected
set contained in the first-two-coordinate projection of a condition's domain.
Thus the required smallness of the protected set follows from the condition
itself, rather than being postulated separately.

The theorem concerns ambient partial Boolean conditions. Interpreting these
permutations as **internal ground-model objects**, constructing their action
on hereditary forcing names, and proving the resulting atomic forcing laws
are still outstanding.
-/

namespace Boffa.ProtectedDisplacement

open Boffa Boffa.FiberPermutations
open Cardinal

universe u
variable {V K Xi : Type u}

/-- A subset of the projected domain of a small condition is small. -/
theorem protected_small {κ : Cardinal.{u}}
    (p : SmallBits κ ((V × K) × Xi))
    (B : Set (V × K))
    (hB : B ⊆ Prod.fst '' bitDomain p.bits) : #B < κ := by
  have hinj : #B ≤ #(Prod.fst '' bitDomain p.bits) :=
    Cardinal.mk_le_mk_of_subset hB
  exact hinj.trans_lt (projected_domain_small p)

/-- The protected-coordinate form of the manuscript's permutation lemma.
Unlike the underlying fiber-permutation theorem, this result does not
request a separate cardinal bound for `B`: it follows from `hB` and the
smallness of the original condition. -/
theorem exists_compatible_with_protected_domain
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hcarrier : κ ≤ #K)
    (p : SmallBits κ ((V × K) × Xi))
    (B : Set (V × K))
    (hB : B ⊆ Prod.fst '' bitDomain p.bits)
    (g : Equiv.Perm V)
    (hg : ∀ c ∈ B, g c.1 = c.1) :
    ∃ (σ : V → Equiv.Perm K) (q : SmallBits κ ((V × K) × Xi)),
      (∀ c : (V × K) × Xi, c.1 ∈ B → bitPerm g σ c = c) ∧
      Extends q.bits p.bits ∧
      Extends q.bits (SmallBits.permute (bitPerm g σ) p).bits := by
  exact exists_compatible_bitPerm κ hκ hcarrier p B g hg
    (protected_small p B hB)

/-- Every protected row in the domain of a partial bit condition retains
its old Boolean value after the permitted displacement. -/
theorem protected_bits_unchanged
    (p : PartialBits ((V × K) × Xi))
    (g : Equiv.Perm V) (σ : V → Equiv.Perm K)
    (B : Set (V × K))
    (hfix : ∀ c : (V × K) × Xi, c.1 ∈ B → bitPerm g σ c = c)
    (c : (V × K) × Xi) (hc : c.1 ∈ B) :
    permuteBits (bitPerm g σ) p c = p c := by
  have h := hfix c hc
  simpa only [h] using (permuteBits_apply (bitPerm g σ) p c)

end Boffa.ProtectedDisplacement
