import Boffa.ForcingSymmetry
import Boffa.InternalPackedTermEvaluation

/-!
# Evaluation across transported forcing quotients

The actual first-order packed evaluator is invariant under the membership
isomorphism induced by an atomic forcing symmetry.  In particular, an
output uniquely evaluated in the original quotient transports to the unique
output in the transported quotient. This avoids an assumption that a selected
name for the output is fixed by the permutation.

This component does **not** construct the atomic symmetry for the internal
set-name forcing, nor the required fixed-parameter/row action. Those are
separate obligations of Lemma 2.
-/

namespace Boffa.TransportedEvaluation

open MembershipLanguage ForcingSemantics GenericQuotient ForcingSymmetry
  InternalPackedTermEvaluation

universe u v
variable {P : Type u} {Name : Type v} [Preorder P]
variable {F : AtomicForcing P Name}

/-- `Eval` is transported by the *actual* quotient isomorphism; the two
quotients are not identified or treated as a single extension. -/
theorem eval_transport (σ : Symmetry F) (G : Set P)
    (hG : OrderFilter G)
    (A code rows output : Carrier F G hG) :
    Eval (relation F (transport σ G) (filter_transport σ G hG))
      (quotientMap σ G hG A)
      (quotientMap σ G hG code)
      (quotientMap σ G hG rows)
      (quotientMap σ G hG output) ↔
    Eval (relation F G hG) A code rows output := by
  exact eval_iso (quotientIso σ G hG) A code rows output

/-- If the original quotient has a uniquely evaluated output, its image is
precisely the uniquely evaluated output in the transported quotient. -/
theorem eval_transport_unique (σ : Symmetry F) (G : Set P)
    (hG : OrderFilter G)
    (A code rows output : Carrier F G hG)
    (hEval : Eval (relation F G hG) A code rows output)
    (hUnique : ∀ z : Carrier F G hG,
      Eval (relation F G hG) A code rows z → z = output) :
    Eval (relation F (transport σ G) (filter_transport σ G hG))
      (quotientMap σ G hG A)
      (quotientMap σ G hG code)
      (quotientMap σ G hG rows)
      (quotientMap σ G hG output) ∧
    (∀ z : Carrier F (transport σ G) (filter_transport σ G hG),
      Eval (relation F (transport σ G) (filter_transport σ G hG))
        (quotientMap σ G hG A)
        (quotientMap σ G hG code)
        (quotientMap σ G hG rows) z →
      z = quotientMap σ G hG output) := by
  constructor
  · exact (eval_transport σ G hG A code rows output).mpr hEval
  · intro z hz
    obtain ⟨x, rfl⟩ := (quotientEquiv σ G hG).surjective z
    exact congrArg (quotientMap σ G hG)
      (hUnique x ((eval_transport σ G hG A code rows x).mp hz))

/-- The evaluated output need not have an invariant *name*. Equality of
transported evaluations is enough, provided the displayed inputs agree. -/
theorem eval_transport_with_identified_inputs (σ : Symmetry F) (G : Set P)
    (hG : OrderFilter G)
    (A code rows output : Carrier F G hG)
    (A' code' rows' : Carrier F (transport σ G) (filter_transport σ G hG))
    (hA : quotientMap σ G hG A = A')
    (hcode : quotientMap σ G hG code = code')
    (hrows : quotientMap σ G hG rows = rows')
    (hEval : Eval (relation F G hG) A code rows output)
    (hUnique : ∀ z : Carrier F G hG,
      Eval (relation F G hG) A code rows z → z = output) :
    ∃! z : Carrier F (transport σ G) (filter_transport σ G hG),
      Eval (relation F (transport σ G) (filter_transport σ G hG))
        A' code' rows' z := by
  obtain ⟨hex, huniq⟩ :=
    eval_transport_unique σ G hG A code rows output hEval hUnique
  refine ⟨quotientMap σ G hG output, ?_, ?_⟩
  · simpa only [hA, hcode, hrows] using hex
  · intro z hz
    apply huniq
    simpa only [hA, hcode, hrows] using hz

end Boffa.TransportedEvaluation
