import Boffa.TransportedEvaluation

/-!
# Transported evaluation and stabilizer invariance

The output of a uniquely defined evaluator is transported along an actual
forcing quotient isomorphism. If two comparison quotients have the same
old membership trace and the copied inputs transform equivariantly, then
this trace is invariant under the input permutation.

Crucial scope: `traceSource` and `traceTarget` are explicit hypotheses. Their
simultaneous validity must ultimately be derived using a common condition
for the *specific internal set-name forcing*, not assumed from an abstract
symmetry alone. This module does not assert Lemma 2 or Con(NF).
-/

namespace Boffa.TransportedPullbackStabilizer

open MembershipLanguage ForcingSemantics GenericQuotient ForcingSymmetry
  InternalPackedTermEvaluation Boffa.TransportedEvaluation

universe u v w
variable {P : Type u} {Name : Type v} {X : Type w} [Preorder P]
variable {F : AtomicForcing P Name}

/-- The unique transported evaluation is the intended target output whenever
its graph, code and row tuple are the transported source inputs. -/
theorem target_output_eq_transport (σ : Symmetry F) (G : Set P)
    (hG : OrderFilter G)
    (A code rows z : Carrier F G hG)
    (A' code' rows' z' :
      Carrier F (transport σ G) (filter_transport σ G hG))
    (hA : quotientMap σ G hG A = A')
    (hcode : quotientMap σ G hG code = code')
    (hrows : quotientMap σ G hG rows = rows')
    (hEval : Eval (relation F G hG) A code rows z)
    (hUnique : ∀ w : Carrier F G hG,
      Eval (relation F G hG) A code rows w → w = z)
    (hTargetEval :
      Eval (relation F (transport σ G) (filter_transport σ G hG))
        A' code' rows' z') :
    z' = quotientMap σ G hG z := by
  obtain ⟨_, huniq⟩ :=
    eval_transport_unique σ G hG A code rows z hEval hUnique
  apply huniq
  simpa only [hA, hcode, hrows] using hTargetEval

/-- A comparison between the *same* old truth trace in the two generic
quotients yields invariance. The target membership test is evaluated at
`g x`, not `x`: this is the permutation action on copied inputs. -/
theorem trace_invariant (σ : Symmetry F) (G : Set P)
    (hG : OrderFilter G)
    (g : X ≃ X) (Y : X → Prop)
    (input : X → Carrier F G hG)
    (targetInput : X →
      Carrier F (transport σ G) (filter_transport σ G hG))
    (z : Carrier F G hG)
    (z' : Carrier F (transport σ G) (filter_transport σ G hG))
    (hInput : ∀ x, quotientMap σ G hG (input x) = targetInput (g x))
    (hOutput : quotientMap σ G hG z = z')
    (hSource : ∀ x,
      relation F G hG (input x) z ↔ Y x)
    (hTarget : ∀ x,
      relation F (transport σ G) (filter_transport σ G hG)
        (targetInput x) z' ↔ Y x) :
    ∀ x, Y (g x) ↔ Y x := by
  intro x
  have hmem := quotientMap_mem_iff σ G hG (input x) z
  rw [hInput x, hOutput] at hmem
  exact (hTarget (g x)).symm.trans (hmem.trans (hSource x))

/-- Combine uniqueness of the evaluator with the membership comparison.
The conclusion is an actual invariance theorem, not an assumption of
output-name invariance. The two trace hypotheses are deliberately visible. -/
theorem trace_invariant_of_unique_evaluation (σ : Symmetry F) (G : Set P)
    (hG : OrderFilter G)
    (g : X ≃ X) (Y : X → Prop)
    (input : X → Carrier F G hG)
    (targetInput : X →
      Carrier F (transport σ G) (filter_transport σ G hG))
    (A code rows z : Carrier F G hG)
    (A' code' rows' z' :
      Carrier F (transport σ G) (filter_transport σ G hG))
    (hInput : ∀ x, quotientMap σ G hG (input x) = targetInput (g x))
    (hA : quotientMap σ G hG A = A')
    (hcode : quotientMap σ G hG code = code')
    (hrows : quotientMap σ G hG rows = rows')
    (hEval : Eval (relation F G hG) A code rows z)
    (hUnique : ∀ w : Carrier F G hG,
      Eval (relation F G hG) A code rows w → w = z)
    (hTargetEval :
      Eval (relation F (transport σ G) (filter_transport σ G hG))
        A' code' rows' z')
    (hSource : ∀ x, relation F G hG (input x) z ↔ Y x)
    (hTarget : ∀ x,
      relation F (transport σ G) (filter_transport σ G hG)
        (targetInput x) z' ↔ Y x) :
    ∀ x, Y (g x) ↔ Y x := by
  have hout := target_output_eq_transport σ G hG A code rows z
    A' code' rows' z' hA hcode hrows hEval hUnique hTargetEval
  exact trace_invariant σ G hG g Y input targetInput z z'
    hInput hout.symm hSource hTarget

end Boffa.TransportedPullbackStabilizer
