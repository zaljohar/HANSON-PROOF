import Boffa.InternalGroundPostfixedTransport
import Boffa.InternalNameRelations

/-!
# A genuine ground-coded image of a forcing-equality witness

Previous symmetry components quantified over a transformed witness `S : M` but
had not constructed it. Here the image is explicitly constructed by bounded
first-order Separation, via `InternalNameRelations.tripleGraph`.

The graph codes `⟨p,a,b⟩` precisely when the original relation contains
`⟨q,x,y⟩` with `F(q)=p`, `H(x)=a` and `H(y)=b` (written as internal
relational assertions). The quantifiers range over the ground structure.

This module does NOT construct the full hereditary-name automorphism H or
prove that it preserves the postfixed equality clause. Those are still
mathematical obligations; see V31_STATUS.md.
-/

namespace Boffa.InternalGroundWitnessImage

open MembershipLanguage InternalSets InternalFunctions
  InternalFunctionFormulas InternalNameRelations
  InternalGroundPostfixedTransport

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Context `[p,a,b,R,F,H]`. The three outer existentials introduce,
    successively, `q`, `x`, `y`; in the resulting context we have
    `[y,x,q,p,a,b,R,F,H]`. All operations are first-order. -/
def imageFormula : Formula 6 :=
  ((tripleAt 6 2 1 0).and
    ((relAt 7 2 3).and ((relAt 8 1 4).and (relAt 8 0 5)))).exists_.exists_.exists_

/-- A single parameter vector for the three actual ground relation graphs. -/
def imageParams (R F H : M) : Fin 3 → M :=
  extend R (extend F (extend H Fin.elim0))

/-- This is an actual object *in the ground model*, produced by Separation
    inside the threefold Cartesian product. -/
noncomputable def imageGraph (hZF : ZFModel E)
    (P D R F H : M) : M :=
  tripleGraph hZF imageFormula (imageParams R F H) P D D

/-- The image relation is an actual ground-coded ternary relation. -/
theorem imageGraph_typed (hZF : ZFModel E) (P D R F H : M) :
    IsTripleRelation E (imageGraph hZF P D R F H) P D D := by
  exact tripleGraph_typed hZF imageFormula (imageParams R F H) P D D

/-- Semantic characterization of the image coding. Unlike a meta-level
    image, its left side is membership in a constructed ground set. -/
theorem imageGraph_spec (hZF : ZFModel E)
    (P D R F H p a b : M) :
    TripleRel E (imageGraph hZF P D R F H) p a b ↔
      E p P ∧ E a D ∧ E b D ∧
      ∃ q x y : M,
        TripleRel E R q x y ∧ Rel E F q p ∧
        Rel E H x a ∧ Rel E H y b := by
  rw [imageGraph, triple_tripleGraph]
  simp only [imageFormula, imageParams, realize_exists, realize_and,
    realize_tripleAt, realize_relAt]
  rfl

/-- From explicit internal graphs representing the two permutations we
    obtain a *ground-coded* forward witness. There is NO premise saying
    that some transformed witness exists. The only remaining assumption
    is preservation of the postfixed predicate by the constructed image. -/
theorem forward_ground_transport_of_image
    (hZF : ZFModel E) (P D F H : M)
    (condition name : M ≃ M) (postfixed : M → Prop)
    (hcondition : ∀ p : M, E p P →
      E (condition p) P ∧ Rel E F p (condition p))
    (hname : ∀ a : M, E a D →
      E (name a) D ∧ Rel E H a (name a))
    (htyped : ∀ R p a b : M, postfixed R →
      TripleRel E R p a b → E p P ∧ E a D ∧ E b D)
    (hpost : ∀ R : M, postfixed R →
      postfixed (imageGraph hZF P D R F H)) :
    ForwardGroundTransport E postfixed condition name := by
  intro R hR
  refine ⟨imageGraph hZF P D R F H, hpost R hR, ?_⟩
  intro p a b hmem
  obtain ⟨hp, ha, hb⟩ := htyped R p a b hR hmem
  obtain ⟨hp', hFp⟩ := hcondition p hp
  obtain ⟨ha', hHa⟩ := hname a ha
  obtain ⟨hb', hHb⟩ := hname b hb
  exact (imageGraph_spec hZF P D R F H (condition p) (name a) (name b)).2
    ⟨hp', ha', hb', p, a, b, hmem, hFp, hHa, hHb⟩

end Boffa.InternalGroundWitnessImage
