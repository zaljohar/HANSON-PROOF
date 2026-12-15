import Boffa.GroundNameMap
import Boffa.UniqueEvaluation

/-!
# Constructed ground pullbacks and their forcing symmetry

This module combines actual ground-generic truth, Separation/Replacement,
a unique standard evaluator, and dense simultaneous decisions. It constructs
a ground subset of the original ground domain and derives the forced
membership description needed by the symmetry comparison. Groundness,
local membership description, and invariance are conclusions here.

The concrete internal atomic presentation, copied-name assignment, evaluator
and its unique-value property, and simultaneous-decision density remain
inputs. The invariant conclusion applies to each displayed symmetry fixing
the evaluator parameters, acting correctly on the copied names, and having
a compatible image of the constructed condition. No internal finite support
or complete manuscript instantiation is asserted by this component theorem.
-/

namespace Boffa.GroundSupport

open MembershipLanguage ForcingSemantics GenericQuotient ForcingTruth
open GroundPoset ForcingTranslation GroundNameMap ForcingPullback

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}
variable {S : Poset E} {k : ℕ} {L : Language k} {params : Fin k → M}
variable {F : AtomicForcing (Condition S) Name} {nval : Name → M}

/-- The actual external extension of a ground subset, restricted to its
represented ground domain. -/
def groundSubset {D : M} (Y : M) : Set (Domain E D) := {x | E x.val Y}

/-- The exact symmetry conclusion: every displayed name/condition symmetry
with fixed parameters, the required copy action, and compatibility preserves
the constructed ground subset. This does not assert that a finite stabilizer
has already been constructed. -/
def InvariantAt (F : AtomicForcing (Condition S) Name)
    {D : M} (τ : Domain E D → Name) {n : ℕ} (env : Fin n → Name)
    (p : Condition S) (Y : M) : Prop :=
  ∀ (s : ForcingSymmetry.Symmetry F) (g : Domain E D ≃ Domain E D),
    (∀ j, s.names (env j) = env j) →
    (∀ x, s.names (τ x) = τ (g x)) →
    (∃ q : Condition S, q ≤ p ∧ q ≤ s.condition p) →
    ∀ x : Domain E D, E x.val Y ↔ E (g x).val Y

/-- A ground forcing pullback, simultaneous decisions, and forced unique
evaluation imply the full positive/negative description. The negative case
uses uniqueness to pass from failure of universal membership to universal
nonmembership; it is not assumed as a separate description premise. -/
theorem describes_of_unique [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    {D : M} (τ : Domain E D → Name) (p : Condition S)
    {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → Name) (Y : M)
    (hY : IsForcingPullback F p τ (memberAssertion eval) env Y)
    (hdec : ∀ x : Domain E D,
      Decision F (memberAssertion eval) (extend (τ x) env) p)
    (hUnique : Forces F p eval.existsUnique env) :
    Describes F eval env τ p (groundSubset (E := E) (D := D) Y) := by
  intro x
  constructor
  · intro hx
    exact (hY.2 x).mp hx
  · intro hx
    rcases hdec x with hpos | hneg
    · exact False.elim (hx ((hY.2 x).mpr hpos))
    · exact UniqueEvaluation.forces_nonmember_of_unique hZF R p eval env (τ x) hUnique hneg

/-- A prescribed original generic containing a uniquely evaluated object
supplies an actual deciding condition and an actual ground pullback. The
forced description and symmetry invariance are both derived, not supplied.
No external evaluation of an internally nonstandard code is performed. -/
theorem generic_has_ground_description [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    {D : M} {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → Name)
    (hdense : Dense (fun p : Condition S => ∀ x : Domain E D,
      Decision F (memberAssertion eval) (extend (τ x) env) p))
    (G : Set (Condition S)) (hG : Generic S G)
    (hUnique : Realize (relation F G hG.filter) eval.existsUnique
      (fun i => nameClass F G hG.filter (env i))) :
    ∃ p ∈ G, ∃ Y : M,
      IsForcingPullback F p τ (memberAssertion eval) env Y ∧
      Forces F p eval.existsUnique env ∧
      Describes F eval env τ p (groundSubset (E := E) (D := D) Y) ∧
      (∀ (H : Set (Condition S)) (hH : Generic S H), p ∈ H →
        ∀ x : Domain E D,
          (E x.val Y ↔ Realize (relation F H hH.filter) (memberAssertion eval)
            (fun i => nameClass F H hH.filter (extend (τ x) env i)))) ∧
      InvariantAt F τ env p Y := by
  obtain ⟨p₀, hp₀G, hp₀Unique⟩ :=
    (GroundForcing.truth hZF R G hG eval.existsUnique env).mp hUnique
  obtain ⟨q, hqG, hqDec⟩ := generic_meets_indexed_decisions hZF R dτ
    (memberAssertion eval) env hdense G hG
  obtain ⟨p, hpG, hpp₀, hpq⟩ := hG.filter.directed p₀ hp₀G q hqG
  have hpUnique := forces_mono F hpp₀ eval.existsUnique env hp₀Unique
  have hpDec : ∀ x : Domain E D,
      Decision F (memberAssertion eval) (extend (τ x) env) p :=
    fun x => decision_mono F (memberAssertion eval) (extend (τ x) env) hpq (hqDec x)
  obtain ⟨Y, hY, hUniform⟩ :=
    exists_uniform_ground_pullback hZF R dτ p (memberAssertion eval) env hpDec
  have hDescribes := describes_of_unique hZF R τ p eval env Y hY hpDec hpUnique
  have hExists := UniqueEvaluation.forces_exists_of_unique hZF R p eval env hpUnique
  refine ⟨p, hpG, Y, hY, hpUnique, hDescribes, hUniform, ?_⟩
  intro s g henv hcopy hcompatible x
  exact invariant_of_compatible F eval env τ s g henv hcopy hDescribes hExists hcompatible x

/-- The ground subset is the actual membership pullback of any specified
unique evaluator value in the original generic quotient. Its invariance is
derived for every symmetry satisfying the displayed fixed-parameter, copy,
and compatibility requirements. The actual manuscript evaluator and forcing
construction still have to instantiate those data. -/
theorem exists_ground_invariant_pullback [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    {D : M} {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → Name)
    (hdense : Dense (fun p : Condition S => ∀ x : Domain E D,
      Decision F (memberAssertion eval) (extend (τ x) env) p))
    (G : Set (Condition S)) (hG : Generic S G)
    (hUnique : Realize (relation F G hG.filter) eval.existsUnique
      (fun i => nameClass F G hG.filter (env i)))
    (z : Carrier F G hG.filter)
    (hz : Realize (relation F G hG.filter) eval
      (extend z (fun i => nameClass F G hG.filter (env i)))) :
    ∃ p ∈ G, ∃ Y : M, Subset E Y D ∧
      (∀ x : Domain E D,
        E x.val Y ↔ relation F G hG.filter (nameClass F G hG.filter (τ x)) z) ∧
      InvariantAt F τ env p Y := by
  obtain ⟨p, hpG, Y, hY, _, _, hUniform, hInvariant⟩ :=
    generic_has_ground_description hZF R dτ eval env hdense G hG hUnique
  refine ⟨p, hpG, Y, hY.1, ?_, hInvariant⟩
  intro x
  have hTruth := hUniform G hG hpG x
  rw [map_extend] at hTruth
  exact hTruth.trans (UniqueEvaluation.memberAssertion_iff_at_unique eval
    (fun i => nameClass F G hG.filter (env i))
    (nameClass F G hG.filter (τ x)) z hUnique hz)

end Boffa.GroundSupport
