import Boffa.GreatestPostfixedTransport
import Boffa.InternalNameRelations

/-!
# Transport of ground-coded postfixed forcing-equality witnesses

Unlike `GreatestPostfixedTransport`, this module quantifies only over actual
objects `R : M` of the ground membership structure.  A witness is admitted
only when its set-code `R` meets the specified first-order postfixed criterion.

This is the right quantifier shape for the equality construction in the
possibly nonstandard ground model.  An external relation on `M` is **not**
silently substituted for an actual ground set.

The theorem does NOT construct the ground-name action, nor the ground graph
that represents the transformed witness.  It explicitly identifies the latter
as the remaining mathematical obligation (`TransportWitnesses`).
-/

namespace Boffa.InternalGroundPostfixedTransport

open Boffa.InternalNameRelations

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A postfixed equality witness is an actual ground object `R`, not a
metatheoretic ternary relation.  `postfixed` can be instantiated with the
fixed internal formula expressing the manuscript's recursive clause. -/
structure GroundWitness (E : M → M → Prop)
    (postfixed : M → Prop) (R : M) : Prop where
  admissible : postfixed R

/-- The union of all ground-coded postfixed witnesses, stated extensionally.
The point is that `R` ranges over the *actual domain* of the ground model. -/
def GreatestGround (E : M → M → Prop)
    (postfixed : M → Prop) (p a b : M) : Prop :=
  ∃ R : M, postfixed R ∧ TripleRel E R p a b

/-- A concrete ground witness can be pushed forward along the symmetry.
The demanded `S : M` must itself be a ground object.  The formula states
both preservation of postfixedness and the exact transport of its triples. -/
def ForwardGroundTransport (E : M → M → Prop)
    (postfixed : M → Prop) (condition name : M ≃ M) : Prop :=
  ∀ R : M, postfixed R →
    ∃ S : M, postfixed S ∧
      ∀ p a b : M,
        TripleRel E R p a b →
          TripleRel E S (condition p) (name a) (name b)

/-- Transporting actual ground witnesses in both directions is enough to
transport the greatest ground-coded postfixed relation. -/
theorem greatestGround_equivariant
    (postfixed : M → Prop) (condition name : M ≃ M)
    (hforward : ForwardGroundTransport E postfixed condition name)
    (hbackward : ForwardGroundTransport E postfixed
      condition.symm name.symm)
    (p a b : M) :
    GreatestGround E postfixed (condition p) (name a) (name b) ↔
      GreatestGround E postfixed p a b := by
  constructor
  · rintro ⟨R, hR, hmem⟩
    obtain ⟨S, hS, htransport⟩ := hbackward R hR
    exact ⟨S, hS, by simpa using
      (htransport (condition p) (name a) (name b) hmem)⟩
  · rintro ⟨R, hR, hmem⟩
    obtain ⟨S, hS, htransport⟩ := hforward R hR
    exact ⟨S, hS, htransport p a b hmem⟩

/-- Strong, *two-sided* transport can be provided by an actual ground-coded
relation transformer.  We do not infer groundness from an arbitrary
external permutation of the model's carrier. -/
def GroundWitnessEquivariance (E : M → M → Prop)
    (postfixed : M → Prop) (condition name : M ≃ M)
    (transform : M → M) : Prop :=
  ∀ R : M, postfixed R →
    postfixed (transform R) ∧
      ∀ p a b : M,
        TripleRel E (transform R) (condition p) (name a) (name b) ↔
          TripleRel E R p a b

/-- A transported, ground-coded witness pushes forward without selecting
any metatheoretic relation. -/
theorem forward_of_ground_transform
    (postfixed : M → Prop) (condition name : M ≃ M)
    (transform : M → M)
    (h : GroundWitnessEquivariance E postfixed condition name transform) :
    ForwardGroundTransport E postfixed condition name := by
  intro R hR
  refine ⟨transform R, (h R hR).1, ?_⟩
  intro p a b hmem
  exact ((h R hR).2 p a b).2 hmem

/-- The two actual ground-coded relation transformers give the exact
invariance of the manuscript-shaped greatest-postfixed equality. -/
theorem greatestGround_of_ground_transformers
    (postfixed : M → Prop) (condition name : M ≃ M)
    (forward backward : M → M)
    (hf : GroundWitnessEquivariance E postfixed condition name forward)
    (hb : GroundWitnessEquivariance E postfixed
      condition.symm name.symm backward)
    (p a b : M) :
    GreatestGround E postfixed (condition p) (name a) (name b) ↔
      GreatestGround E postfixed p a b := by
  exact greatestGround_equivariant postfixed condition name
    (forward_of_ground_transform postfixed condition name forward hf)
    (forward_of_ground_transform postfixed condition.symm name.symm backward hb)
    p a b

end Boffa.InternalGroundPostfixedTransport
