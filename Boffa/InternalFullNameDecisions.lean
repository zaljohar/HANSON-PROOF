import Boffa.InternalSetNameRepresentation
import Boffa.InternalCheckNames
import Boffa.InternalManuscriptDecisions

/-!
# Full set-name decisions and ground traces at the manuscript cardinal

The forcing is the exact internal triple-coordinate forcing at
kappa = |V_(omega squared)|^+. Its full set-name atomic presentation and
the check-name assignment are now constructed, so the former representation
and canonical-name callbacks are absent from the check-name endpoints.

The trace theorem allows arbitrary parameters from the generic quotient.
It does not yet identify the manuscript's copied graph, copied tuples,
constructible hierarchy, or internally finite stabilizers.
-/

namespace Boffa.InternalFullNameDecisions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalForcingCardinals InternalRankReservoir InternalFiniteSequences
  ForcingSemantics ForcingTranslation GenericQuotient GroundNameMap

universe u
variable {M : Type u} {E : M → M → Prop}

abbrev Condition (hZF : ZFModel E) (hAC : Choice E) (I : M) :=
  InternalManuscriptDecisions.Condition hZF hAC I

abbrev Name (hZF : ZFModel E) (hAC : Choice E) (I : M) :=
  InternalSetNames.Name E (InternalManuscriptDecisions.forcing hZF hAC I).carrier

noncomputable def orderGraph (hZF : ZFModel E) (hAC : Choice E) (I : M) : M :=
  InternalSetNameRepresentation.inclusionOrder hZF
    (InternalManuscriptDecisions.forcing hZF hAC I).carrier

theorem order_representation (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (q p : Condition hZF hAC I) : Rel E (orderGraph hZF hAC I) q.val p.val ↔ q ≤ p :=
  InternalSetNameRepresentation.partial_order_representation hZF
    (InternalTripleForcing.coordinates hZF I (kappa hZF hAC))
    (InternalBitNames.booleans hZF) (kappa hZF hAC) q p

noncomputable def atomic (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    AtomicForcing (Condition hZF hAC I) (Name hZF hAC I) :=
  InternalSetNameForcing.atomic hZF (InternalManuscriptDecisions.forcing hZF hAC I)
    (orderGraph hZF hAC I) (order_representation hZF hAC I)

noncomputable def parameters (hZF : ZFModel E) (hAC : Choice E) (I : M) : Fin 2 → M :=
  InternalSetNameRepresentation.parameters
    (InternalManuscriptDecisions.forcing hZF hAC I).carrier (orderGraph hZF hAC I)

theorem representation (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    Representation InternalSetNameRepresentation.language E (parameters hZF hAC I)
      (atomic hZF hAC I) Subtype.val Subtype.val :=
  InternalSetNameRepresentation.representation hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I)

theorem empty_condition (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    E (empty hZF) (InternalManuscriptDecisions.forcing hZF hAC I).carrier := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses hZF hAC
  apply (InternalManuscriptDecisions.condition_iff hZF hAC I _).mpr
  exact InternalForcing.empty_small hZF _ _ _
    ⟨empty hZF, witnesses_nonempty_bound hZF hw⟩

noncomputable def topCondition (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    Condition hZF hAC I := ⟨empty hZF, empty_condition hZF hAC I⟩

theorem le_topCondition (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (p : Condition hZF hAC I) : p ≤ topCondition hZF hAC I := by
  intro x hx
  exact False.elim (mem_empty hZF x hx)

noncomputable def checkName (hZF : ZFModel E) (hAC : Choice E) (I x : M) :
    Name hZF hAC I := InternalCheckNames.name hZF (empty_condition hZF hAC I) x

noncomputable def checkDefinable (hZF : ZFModel E) (hAC : Choice E) (I X : M) :
    DefinableNames Subtype.val (fun x : Domain E X => checkName hZF hAC I x.val) :=
  InternalCheckNames.definableNames hZF (empty_condition hZF hAC I) X

theorem truth (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    {n : ℕ} (a : Formula n) (env : Fin n → Name hZF hAC I) :
    Realize (relation (atomic hZF hAC I) G hG.filter) a
      (fun i => nameClass (atomic hZF hAC I) G hG.filter (env i)) ↔
      ∃ p ∈ G, Forces (atomic hZF hAC I) p a env :=
  GroundForcing.truth hZF (representation hZF hAC I) G hG a env

theorem exists_generic_with_truth [Countable M] (hZF : ZFModel E)
    (hAC : Choice E) (I : M) :
    ∃ (G : Set (Condition hZF hAC I))
      (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G),
      ∀ (n : ℕ) (a : Formula n) (env : Fin n → Name hZF hAC I),
        Realize (relation (atomic hZF hAC I) G hG.filter) a
          (fun i => nameClass (atomic hZF hAC I) G hG.filter (env i)) ↔
          ∃ p ∈ G, Forces (atomic hZF hAC I) p a env := by
  obtain ⟨G, hG⟩ := InternalManuscriptDecisions.exists_generic hZF hAC I
  exact ⟨G, hG, fun _ a env => truth hZF hAC I G hG a env⟩

theorem indexed_decisions_dense (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {τ : Domain E X → Name hZF hAC I} (dτ : DefinableNames Subtype.val τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name hZF hAC I) :
    Dense (fun p : Condition hZF hAC I =>
      ∀ x : Domain E X, Decision (atomic hZF hAC I) a (extend (τ x) env) p) :=
  InternalManuscriptDecisions.indexed_decisions_dense hZF hAC hX
    (representation hZF hAC I) dτ a env

theorem check_decisions_dense (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name hZF hAC I) :
    Dense (fun p : Condition hZF hAC I => ∀ x : Domain E X,
      Decision (atomic hZF hAC I) a (extend (checkName hZF hAC I x.val) env) p) :=
  indexed_decisions_dense hZF hAC hX (checkDefinable hZF hAC I X) a env

theorem ground_truth_pullback (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {τ : Domain E X → Name hZF hAC I} (dτ : DefinableNames Subtype.val τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name hZF hAC I)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) :
    ∃ Y : M, Subset E Y X ∧ ∀ x : Domain E X,
      E x.val Y ↔ Realize (relation (atomic hZF hAC I) G hG.filter) a
        (fun i => nameClass (atomic hZF hAC I) G hG.filter (extend (τ x) env i)) :=
  InternalManuscriptDecisions.ground_truth_pullback hZF hAC hX
    (representation hZF hAC I) dτ a env G hG

theorem check_truth_pullback (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name hZF hAC I)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) :
    ∃ Y : M, Subset E Y X ∧ ∀ x : Domain E X,
      E x.val Y ↔ Realize (relation (atomic hZF hAC I) G hG.filter) a
        (fun i => nameClass (atomic hZF hAC I) G hG.filter
          (extend (checkName hZF hAC I x.val) env i)) :=
  ground_truth_pullback hZF hAC hX (checkDefinable hZF hAC I X) a env G hG

/-- Every extension object has an actual ground membership trace on X.
The object may be any quotient element, with arbitrary name parameters. -/
theorem ground_member_trace (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (z : Carrier (atomic hZF hAC I) G hG.filter) :
    ∃ Y : M, Subset E Y X ∧ ∀ x : Domain E X,
      E x.val Y ↔ relation (atomic hZF hAC I) G hG.filter
        (nameClass (atomic hZF hAC I) G hG.filter (checkName hZF hAC I x.val)) z := by
  obtain ⟨b, rfl⟩ := nameClass_surjective (atomic hZF hAC I) G hG.filter z
  exact check_truth_pullback hZF hAC hX (Formula.member 0 1)
    (fun _ : Fin 1 => b) G hG

theorem finiteSequence_member_trace (hZF : ZFModel E) (hAC : Choice E)
    {I A : M} (hA : Subset E A (reservoir hZF))
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (z : Carrier (atomic hZF hAC I) G hG.filter) :
    ∃ Y : M, Subset E Y (finiteSequences hZF A) ∧
      ∀ x : Domain E (finiteSequences hZF A),
        E x.val Y ↔ relation (atomic hZF hAC I) G hG.filter
          (nameClass (atomic hZF hAC I) G hG.filter (checkName hZF hAC I x.val)) z :=
  ground_member_trace hZF hAC (finiteSequences_subset_reservoir hZF hA) G hG z

end Boffa.InternalFullNameDecisions
