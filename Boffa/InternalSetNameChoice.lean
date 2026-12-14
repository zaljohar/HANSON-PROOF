import Boffa.InternalNameEvaluation
import Boffa.InternalOrdinalChoice
import Boffa.InternalChoiceWellOrdering

/-!
# Ordinary internal Choice in the full actual-name generic quotient

Ground Choice wellorders an actual hereditary family containing a name.
The constructed mixed evaluation graph maps the checked ordinal of indices
to the generic values of that family and covers every member of the given
quotient set. Definable least indices then construct a choice function for
any nonempty family in the quotient. The quotient Choice axiom and an
external wellordering of ground membership are not hypotheses.
-/

namespace Boffa.InternalSetNameChoice

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalSetNameForcing GroundPoset GenericQuotient
  GroundNameMap InternalNameEvaluation InternalOrdinals InternalChoice
  InternalWellOrdering

universe u
variable {M : Type u} {E : M → M → Prop}

/-- An actual ground function taking values among full name codes induces
a name assignment on its entire internal domain. -/
noncomputable def functionName (hZF : ZFModel E) {P D A f : M}
    (hA : ∀ y : M, E y A → IsName E P y) (hf : IsFunction E f D A)
    (x : Domain E D) : Name E P :=
  ⟨Classical.choose (hf.2 x.val x.property), hA _
    (rel_typed hZF hf.1.1 (Classical.choose_spec (hf.2 x.val x.property))).2⟩

theorem rel_functionName (hZF : ZFModel E) {P D A f : M}
    (hA : ∀ y : M, E y A → IsName E P y) (hf : IsFunction E f D A)
    (x : Domain E D) : Rel E f x.val (functionName hZF hA hf x).val :=
  Classical.choose_spec (hf.2 x.val x.property)

/-- The original actual graph is the required standard formula for this
assignment; uniqueness comes from its proved ground functionality. -/
noncomputable def functionDefinable (hZF : ZFModel E) {P D A f : M}
    (hA : ∀ y : M, E y A → IsName E P y) (hf : IsFunction E f D A) :
    DefinableNames Subtype.val (functionName hZF hA hf) where
  arity := 1
  graph := relAt 2 0 1
  params := fun _ => f
  graph_iff := by
    intro x y
    rw [realize_relAt]
    change Rel E f x.val y ↔ y = (functionName hZF hA hf x).val
    constructor
    · intro hxy
      exact hf.1.2 x.val y _ hxy (rel_functionName hZF hA hf x)
    · intro hy
      rw [hy]
      exact rel_functionName hZF hA hf x

/-- Every quotient set has an actual ordinal-indexed functional cover.
The ordinal comes from ground Choice, the graph from actual name-code
Replacement, and coverage from the exact generic occurrence theorem. -/
theorem ordinal_cover (hZF : ZFModel E) (hAC : Choice E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G)
    (A : Carrier (atomic hZF S r horder) G hG.filter) :
    ∃ I f : Carrier (atomic hZF S r horder) G hG.filter,
      IsOrdinal (relation (atomic hZF S r horder) G hG.filter) I ∧
      IsFunctional (relation (atomic hZF S r horder) G hG.filter) f ∧
      ∀ x, relation (atomic hZF S r horder) G hG.filter x A →
        ∃ i, relation (atomic hZF S r horder) G hG.filter i I ∧
          Rel (relation (atomic hZF S r horder) G hG.filter) f i x := by
  let F := atomic hZF S r horder
  let cl := nameClass F G hG.filter
  let j := InternalCheckTransport.checkEmbedding hZF S r horder t htop G hG
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG.filter A
  let D := nameClosure hZF a.property
  have hD := isNameClosure_nameClosure hZF a.property
  have hDnames : ∀ y : M, E y D → IsName E S.carrier y :=
    fun y hy => ⟨D, hy, hD.2.1⟩
  obtain ⟨δ, e, hδ, he⟩ := InternalChoiceWellOrdering.exists_ordinal_bijection hZF hAC D
  let τ := functionName hZF hDnames he.1.1
  let dτ := functionDefinable hZF hDnames he.1.1
  refine ⟨j δ, cl (evaluationName hZF t.property dτ), j.map_isOrdinal hδ,
    evaluation_functional hZF S r horder t htop G hG dτ, ?_⟩
  intro x hxa
  obtain ⟨b, rfl⟩ := nameClass_surjective F G hG.filter x
  obtain ⟨c, p, hcp, _, hbc⟩ :=
    (InternalNameInterpretation.generic_occurrence hZF S r horder G hG b a).mp hxa
  have hcD : E c.val D := (child_mem_closed hZF hD.2.1 hD.1 hcp).1
  obtain ⟨i, hic⟩ := he.2 c.val hcD
  have hiδ : E i δ := (rel_typed hZF he.1.1.1.1 hic).1
  have hτc : τ ⟨i, hiδ⟩ = c := by
    apply Subtype.ext
    exact he.1.1.1.2 i _ c.val (rel_functionName hZF hDnames he.1.1 ⟨i, hiδ⟩) hic
  refine ⟨j i, (j.mem_iff i δ).mpr hiδ, ?_⟩
  apply (rel_evaluationName hZF S r horder t htop G hG dτ _ _).mpr
  refine ⟨⟨i, hiδ⟩, rfl, ?_⟩
  exact hbc.trans (congrArg cl hτc).symm

/-- The full generic quotient satisfies ordinary internal Choice whenever
the ground model satisfies ordinary internal Choice. -/
theorem choice (hZF : ZFModel E) (hAC : Choice E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) :
    Choice (relation (atomic hZF S r horder) G hG.filter) :=
  InternalOrdinalChoice.choice_of_ordinal_covers
    (InternalSetNameZF.zfModel hZF S r horder t htop G hG)
    (ordinal_cover hZF hAC S r horder t htop G hG)

/-- Every full ZFC axiom, including all standard Separation and Replacement
instances and ordinary Choice, holds on the same actual quotient. -/
theorem zfcModel (hZF : ZFModel E) (hAC : Choice E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) :
    ZFCModel (relation (atomic hZF S r horder) G hG.filter) :=
  ⟨InternalSetNameZF.zfModel hZF S r horder t htop G hG,
    choice hZF hAC S r horder t htop G hG⟩

/-- Exact-manuscript specialization uses the already constructed forcing,
order graph, and greatest condition. -/
theorem manuscript_zfcModel (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (InternalFullNameDecisions.Condition hZF hAC I))
    (hG : Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) :
    ZFCModel (relation (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter) :=
  zfcModel hZF hAC (InternalManuscriptDecisions.forcing hZF hAC I)
    (InternalFullNameDecisions.orderGraph hZF hAC I)
    (InternalFullNameDecisions.order_representation hZF hAC I)
    (InternalFullNameDecisions.topCondition hZF hAC I)
    (InternalFullNameDecisions.le_topCondition hZF hAC I) G hG

/-- External countability is used only to choose a ground-generic filter.
The extension's ZFC proof applies to every such generic filter. -/
theorem exists_generic_zfcModel [Countable M] (hZF : ZFModel E) (hAC : Choice E)
    (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t) (p : Condition S) :
    ∃ (G : Set (Condition S)) (hG : Generic S G), p ∈ G ∧
      ZFCModel (relation (atomic hZF S r horder) G hG.filter) := by
  obtain ⟨G, hG, hpG⟩ := GroundPoset.exists_generic S p
  exact ⟨G, hG, hpG, zfcModel hZF hAC S r horder t htop G hG⟩

end Boffa.InternalSetNameChoice
