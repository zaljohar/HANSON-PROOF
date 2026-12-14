import Boffa.TransportedPullbackStabilizer
import Boffa.ProtectedDisplacement

/-!
# A single-condition stabilizer criterion

This theorem removes the two separate quotient-trace hypotheses from an
abstract finite-support comparison.  It derives invariance directly from
membership decisions made by one condition, its transported condition, and
a common stronger condition forcing equality of the two evaluated outputs.

The equality is **forced equality at the common condition**, not literal
equality of names.  In the manuscript's application this is intended to
follow from unique evaluation after transporting the fixed inputs.

This module does not assert that the manuscript's internally coded name
permutation exists or that it satisfies the hypotheses below.  In particular,
those are still outstanding for Lemma 2.
-/

namespace Boffa.CommonConditionStabilizer

open Boffa.ForcingSemantics Boffa.ForcingSymmetry

universe u v w
variable {P : Type u} {Name : Type v} {X : Type w} [Preorder P]
variable {F : AtomicForcing P Name}

/-- One deciding condition and one compatible transported condition suffice
for invariance.  The output name need not be fixed syntactically: equality
forced below the common extension is enough. -/
theorem invariant_of_common_condition
    (σ : Symmetry F) (g : X ≃ X) (input : X → Name) (output : Name)
    (Y : X → Prop) (p q : P)
    (hqOriginal : q ≤ p)
    (hqTransformed : q ≤ σ.condition p)
    (hInput : ∀ x, σ.names (input x) = input (g x))
    (hOutputEq : F.eqv q (σ.names output) output)
    (hPositive : ∀ x, Y x → F.member p (input x) output)
    (hNegative : ∀ x, ¬ Y x →
      ∀ r, r ≤ p → ¬ F.member r (input x) output) :
    ∀ x, Y (g x) ↔ Y x := by
  classical
  intro x
  constructor
  · intro hg
    by_contra hx
    have hmem : F.member q (input (g x)) output :=
      F.member_mono hqOriginal (hPositive (g x) hg)
    have hmem' : F.member q (input (g x)) (σ.names output) :=
      (F.member_congr q (input (g x)) output
        (input (g x)) (σ.names output)
        (F.eqv_refl q (input (g x)))
        (F.eqv_symm q (σ.names output) output hOutputEq)).mp hmem
    have hback : F.member (σ.condition.symm q) (input x) output := by
      apply (σ.member_iff (σ.condition.symm q) (input x) output).mp
      simpa only [hInput x, OrderIso.apply_symm_apply] using hmem'
    have hpre : σ.condition.symm q ≤ p := by
      apply σ.condition.le_iff_le.mp
      simpa only [OrderIso.apply_symm_apply] using hqTransformed
    exact hNegative x hx (σ.condition.symm q) hpre hback
  · intro hx
    by_contra hg
    have hmem : F.member (σ.condition p)
        (σ.names (input x)) (σ.names output) :=
      (σ.member_iff p (input x) output).mpr (hPositive x hx)
    have hmem' : F.member q (input (g x)) (σ.names output) := by
      rw [← hInput x]
      exact F.member_mono hqTransformed hmem
    have htarget : F.member q (input (g x)) output :=
      (F.member_congr q (input (g x)) (σ.names output)
        (input (g x)) output
        (F.eqv_refl q (input (g x))) hOutputEq).mp hmem'
    exact hNegative (g x) hg q hqOriginal htarget

end Boffa.CommonConditionStabilizer
