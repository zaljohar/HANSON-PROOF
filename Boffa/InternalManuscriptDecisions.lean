import Boffa.InternalRankReservoir
import Boffa.InternalZFCDecisions
import Boffa.InternalTripleForcing

/-!
# Decisions at the manuscript's exact reservoir cardinal

The actual poset is Fn_(<kappa)(I times kappa times kappa,2), with
D=V_(omega squared), mu=|D| and kappa=mu^+ all constructed internally.
No cardinal or rank-reservoir existence premise remains. Actual finite
sequence sets over a subset of D are included in D by internal induction.

The full set-name presentation, definable copied-name assignment and unique
evaluator are still explicit inputs. Conditional symmetry invariance does
not construct the intended internally finite stabilizer.
-/

namespace Boffa.InternalManuscriptDecisions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalCardinals InternalForcingCardinals InternalRankReservoir
  InternalFiniteSequences ForcingSemantics ForcingTranslation GroundNameMap
  GenericQuotient

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}

noncomputable def forcing (hZF : ZFModel E) (hAC : Choice E) (I : M) : GroundPoset.Poset E :=
  InternalTripleForcing.forcing hZF I (kappa hZF hAC)

abbrev Condition (hZF : ZFModel E) (hAC : Choice E) (I : M) :=
  GroundPoset.Condition (forcing hZF hAC I)

theorem condition_iff (hZF : ZFModel E) (hAC : Choice E) (I p : M) :
    E p (forcing hZF hAC I).carrier ↔
      IsSmallPartialFunction E p
        (InternalTripleForcing.coordinates hZF I (kappa hZF hAC))
        (InternalBitNames.booleans hZF) (kappa hZF hAC) :=
  InternalTripleForcing.condition_iff hZF I (kappa hZF hAC) p

theorem exists_generic [Countable M] (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    ∃ G : Set (Condition hZF hAC I), GroundPoset.Generic (forcing hZF hAC I) G := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses hZF hAC
  obtain ⟨G, hG, _⟩ := InternalTripleForcing.exists_generic hZF I (kappa hZF hAC)
    ⟨empty hZF, witnesses_nonempty_bound hZF hw⟩
  exact ⟨G, hG⟩

/-- The full generic coordinate function exists at the prescribed bound.
This is a Boolean function, not an assertion that the set-name extension
or its axioms have already been constructed. -/
theorem exists_generic_bit_function [Countable M]
    (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    ∃ G : Set (Condition hZF hAC I), GroundPoset.Generic (forcing hZF hAC I) G ∧
      ∃ f : InternalTripleForcing.TripleInput E I (kappa hZF hAC) → Bool,
        ∀ t b, (∃ p ∈ G, Rel E p.val
          (InternalTripleForcing.triple hZF t.1.val t.2.1.val t.2.2.val)
          (InternalBitNames.codeBool hZF b)) ↔ f t = b := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses hZF hAC
  exact InternalTripleForcing.exists_generic_bit_function hZF I (kappa hZF hAC)
    (witnesses_successorClosed hZF hw) ⟨empty hZF, witnesses_nonempty_bound hZF hw⟩

theorem indexed_decisions_dense (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (Condition hZF hAC I) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E X → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) :
    Dense (fun p : Condition hZF hAC I =>
      ∀ x : Domain E X, Decision F a (extend (τ x) env) p) := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses_for_subset hZF hAC hX
  exact InternalZFCDecisions.indexed_decisions_dense hZF hAC hw R dτ a env

theorem finiteSequence_decisions_dense (hZF : ZFModel E) (hAC : Choice E)
    {I A : M} (hA : Subset E A (reservoir hZF))
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (Condition hZF hAC I) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E (finiteSequences hZF A) → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) :
    Dense (fun p : Condition hZF hAC I =>
      ∀ x : Domain E (finiteSequences hZF A), Decision F a (extend (τ x) env) p) :=
  indexed_decisions_dense hZF hAC (finiteSequences_subset_reservoir hZF hA) R dτ a env

theorem ground_truth_pullback (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (Condition hZF hAC I) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E X → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (forcing hZF hAC I) G) :
    ∃ Y : M, Subset E Y X ∧ ∀ x : Domain E X,
      E x.val Y ↔ Realize (relation F G hG.filter) a
        (fun i => nameClass F G hG.filter (extend (τ x) env i)) := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses_for_subset hZF hAC hX
  exact InternalZFCDecisions.ground_truth_pullback hZF hAC hw R dτ a env G hG

/-- For an externally countable ground model, the generic is also
constructed. The atomic/name representation remains explicit. -/
theorem exists_generic_with_ground_truth_pullback [Countable M]
    (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (Condition hZF hAC I) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E X → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) :
    ∃ (G : Set (Condition hZF hAC I))
      (hG : GroundPoset.Generic (forcing hZF hAC I) G),
      ∃ Y : M, Subset E Y X ∧ ∀ x : Domain E X,
        E x.val Y ↔ Realize (relation F G hG.filter) a
          (fun i => nameClass F G hG.filter (extend (τ x) env i)) := by
  obtain ⟨G, hG⟩ := exists_generic hZF hAC I
  exact ⟨G, hG, ground_truth_pullback hZF hAC hX R dτ a env G hG⟩

theorem ground_invariant_pullback [Countable M] (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (Condition hZF hAC I) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E X → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → Name)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (forcing hZF hAC I) G)
    (hUnique : Realize (relation F G hG.filter) eval.existsUnique
      (fun i => nameClass F G hG.filter (env i)))
    (z : Carrier F G hG.filter)
    (hz : Realize (relation F G hG.filter) eval
      (extend z (fun i => nameClass F G hG.filter (env i)))) :
    ∃ p ∈ G, ∃ Y : M, Subset E Y X ∧
      (∀ x : Domain E X,
        E x.val Y ↔ relation F G hG.filter (nameClass F G hG.filter (τ x)) z) ∧
      GroundSupport.InvariantAt F τ env p Y := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses_for_subset hZF hAC hX
  exact InternalZFCDecisions.ground_invariant_pullback hZF hAC hw R dτ eval env G hG hUnique z hz

theorem finiteSequence_ground_invariant_pullback [Countable M]
    (hZF : ZFModel E) (hAC : Choice E)
    {I A : M} (hA : Subset E A (reservoir hZF))
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (Condition hZF hAC I) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E (finiteSequences hZF A) → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → Name)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (forcing hZF hAC I) G)
    (hUnique : Realize (relation F G hG.filter) eval.existsUnique
      (fun i => nameClass F G hG.filter (env i)))
    (z : Carrier F G hG.filter)
    (hz : Realize (relation F G hG.filter) eval
      (extend z (fun i => nameClass F G hG.filter (env i)))) :
    ∃ p ∈ G, ∃ Y : M, Subset E Y (finiteSequences hZF A) ∧
      (∀ x : Domain E (finiteSequences hZF A),
        E x.val Y ↔ relation F G hG.filter (nameClass F G hG.filter (τ x)) z) ∧
      GroundSupport.InvariantAt F τ env p Y :=
  ground_invariant_pullback hZF hAC (finiteSequences_subset_reservoir hZF hA)
    R dτ eval env G hG hUnique z hz

end Boffa.InternalManuscriptDecisions
