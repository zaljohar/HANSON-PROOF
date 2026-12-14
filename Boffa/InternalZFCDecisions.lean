import Boffa.InternalForcingCardinals
import Boffa.InternalGroundSupport

/-!
# Suitable decision bounds from ZFC with no cardinal-witness premises

The existence endpoints construct a suitable bound for each supplied
ground index set. All cardinal witnesses are obtained from ZFC. The
atomic/name representation and definable assignment are still explicit
data, and the intended manuscript reservoir and exact bound have not
yet been identified with the newly constructed pair-closed hull.
-/

namespace Boffa.InternalZFCDecisions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalChoice InternalCardinals InternalForcingCardinals
  ForcingSemantics ForcingTranslation GroundNameMap GenericQuotient

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}

theorem indexed_decisions_dense (hZF : ZFModel E) (hAC : Choice E)
    {X κ μ s e A B : M} (hw : Witnesses hZF X κ μ s e)
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E X → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) :
    Dense (fun p : InternalForcing.Condition hZF A B κ =>
      ∀ x : Domain E X, Decision F a (extend (τ x) env) p) :=
  InternalForcingDecisions.indexed_decisions_dense hZF hAC hw.1.2.1.1
    hw.1.2.2.1 hw.1.2.2.1 (witnesses_common_bound hZF hw)
    hw.2.2.1 hw.2.2.2 R dτ a env

/-- The ordinal, common injection bound, square injection, and injection
of X are all constructed. No cardinal-witness premise remains. -/
theorem exists_bound_with_indexed_decisions (hZF : ZFModel E) (hAC : Choice E) (X : M) :
    ∃ κ : M, IsCardinal E κ ∧ E (empty hZF) κ ∧
      InternalFreshConditions.SuccessorClosed hZF κ ∧
      ∀ (A B : M) (k : ℕ) (L : Language k) (params : Fin k → M)
        (F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name) (nval : Name → M),
        Representation L E params F Subtype.val nval →
        ∀ (τ : Domain E X → Name), DefinableNames nval τ →
        ∀ (n : ℕ) (a : Formula (n + 1)) (env : Fin n → Name),
          Dense (fun p : InternalForcing.Condition hZF A B κ =>
            ∀ x : Domain E X, Decision F a (extend (τ x) env) p) := by
  obtain ⟨κ, μ, s, e, hw⟩ := exists_witnesses hZF hAC X
  refine ⟨κ, hw.1.2.1, witnesses_nonempty_bound hZF hw,
    witnesses_successorClosed hZF hw, ?_⟩
  intro A B k L params F nval R τ dτ n a env
  exact indexed_decisions_dense hZF hAC hw R dτ a env

theorem ground_truth_pullback (hZF : ZFModel E) (hAC : Choice E)
    {X κ μ s e A B : M} (hw : Witnesses hZF X κ μ s e)
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E X → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (G : Set (InternalForcing.Condition hZF A B κ))
    (hG : GroundPoset.Generic (InternalForcing.poset hZF A B κ) G) :
    ∃ Y : M, Subset E Y X ∧ ∀ x : Domain E X,
      E x.val Y ↔ Realize (relation F G hG.filter) a
        (fun i => nameClass F G hG.filter (extend (τ x) env i)) :=
  InternalGroundSupport.exists_ground_truth_pullback hZF hAC hw.1.2.1.1
    hw.1.2.2.1 hw.1.2.2.1 (witnesses_common_bound hZF hw)
    hw.2.2.1 hw.2.2.2 R dτ a env G hG

/-- Ground truth traces for a suitable bound exist from ZFC. The
remaining universal arguments explicitly identify the represented
atomic/name presentation, assignment, formula, and supplied generic. -/
theorem exists_bound_with_ground_pullbacks (hZF : ZFModel E) (hAC : Choice E) (X : M) :
    ∃ κ : M, IsCardinal E κ ∧
      ∀ (A B : M) (k : ℕ) (L : Language k) (params : Fin k → M)
        (F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name) (nval : Name → M),
        Representation L E params F Subtype.val nval →
        ∀ (τ : Domain E X → Name), DefinableNames nval τ →
        ∀ (n : ℕ) (a : Formula (n + 1)) (env : Fin n → Name)
          (G : Set (InternalForcing.Condition hZF A B κ))
          (hG : GroundPoset.Generic (InternalForcing.poset hZF A B κ) G),
          ∃ Y : M, Subset E Y X ∧ ∀ x : Domain E X,
            E x.val Y ↔ Realize (relation F G hG.filter) a
              (fun i => nameClass F G hG.filter (extend (τ x) env i)) := by
  obtain ⟨κ, μ, s, e, hw⟩ := exists_witnesses hZF hAC X
  refine ⟨κ, hw.1.2.1, ?_⟩
  intro A B k L params F nval R τ dτ n a env G hG
  exact ground_truth_pullback hZF hAC hw R dτ a env G hG

theorem ground_invariant_pullback [Countable M] (hZF : ZFModel E) (hAC : Choice E)
    {X κ μ s e A B : M} (hw : Witnesses hZF X κ μ s e)
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E X → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → Name)
    (G : Set (InternalForcing.Condition hZF A B κ))
    (hG : GroundPoset.Generic (InternalForcing.poset hZF A B κ) G)
    (hUnique : Realize (relation F G hG.filter) eval.existsUnique
      (fun i => nameClass F G hG.filter (env i)))
    (z : Carrier F G hG.filter)
    (hz : Realize (relation F G hG.filter) eval
      (extend z (fun i => nameClass F G hG.filter (env i)))) :
    ∃ p ∈ G, ∃ Y : M, Subset E Y X ∧
      (∀ x : Domain E X,
        E x.val Y ↔ relation F G hG.filter (nameClass F G hG.filter (τ x)) z) ∧
      GroundSupport.InvariantAt F τ env p Y :=
  InternalGroundSupport.exists_ground_invariant_pullback hZF hAC hw.1.2.1.1
    hw.1.2.2.1 hw.1.2.2.1 (witnesses_common_bound hZF hw)
    hw.2.2.1 hw.2.2.2 R dτ eval env G hG hUnique z hz

/-- The conditional symmetry endpoint also has a suitable bound
constructed from ZFC. Only the actual presentation, evaluator, generic,
and qualifying symmetry data remain to be instantiated. -/
theorem exists_bound_with_ground_invariant_pullbacks [Countable M]
    (hZF : ZFModel E) (hAC : Choice E) (X : M) :
    ∃ κ : M, IsCardinal E κ ∧
      ∀ (A B : M) (k : ℕ) (L : Language k) (params : Fin k → M)
        (F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name) (nval : Name → M),
        Representation L E params F Subtype.val nval →
        ∀ (τ : Domain E X → Name), DefinableNames nval τ →
        ∀ (n : ℕ) (eval : Formula (n + 1)) (env : Fin n → Name)
          (G : Set (InternalForcing.Condition hZF A B κ))
          (hG : GroundPoset.Generic (InternalForcing.poset hZF A B κ) G),
          Realize (relation F G hG.filter) eval.existsUnique
            (fun i => nameClass F G hG.filter (env i)) →
          ∀ z : Carrier F G hG.filter,
            Realize (relation F G hG.filter) eval
              (extend z (fun i => nameClass F G hG.filter (env i))) →
            ∃ p ∈ G, ∃ Y : M, Subset E Y X ∧
              (∀ x : Domain E X,
                E x.val Y ↔ relation F G hG.filter (nameClass F G hG.filter (τ x)) z) ∧
              GroundSupport.InvariantAt F τ env p Y := by
  obtain ⟨κ, μ, s, e, hw⟩ := exists_witnesses hZF hAC X
  refine ⟨κ, hw.1.2.1, ?_⟩
  intro A B k L params F nval R τ dτ n eval env G hG hUnique z hz
  exact ground_invariant_pullback hZF hAC hw R dτ eval env G hG hUnique z hz

end Boffa.InternalZFCDecisions
