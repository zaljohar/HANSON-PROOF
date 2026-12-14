import Boffa.InternalTermExtension
import Boffa.InternalGroundFiniteEvaluation

/-!
# The extension with concrete ground finite evaluation

The final bundle retains all earlier construction results and adds the
derived seed reduction, one fixed functional evaluator, and ground finite
evaluation of every member of the concrete copied-graph hierarchy. One
generic and one full-name quotient witness every field. No finite-term,
oldness, decoding or support hypothesis is supplied to `established`.

Finite stabilizers and the exact manuscript consistency endpoint remain
outside this record. The concrete code convention and its standard-formula
adequacy are explicit; comparison with any separately specified internal
formula convention is not silently included.
-/

namespace Boffa.InternalFiniteEvaluationExtension

open MembershipLanguage InternalSets InternalFunctions InternalChoice
  InternalRankReservoir InternalFullNameDecisions InternalNoNewSubsets
  InternalFiniteSequences InternalConstructibleClass InternalTermRepresentability
  InternalTupleTransport InternalPackedTermEvaluation GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

section FixedGeneric

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => embedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

structure Established : Prop where
  previous : InternalTermExtension.Established hZF hAC I G hG
  seed_reduced_representation : ∀ (R C L : M) (z : Q),
    InHierarchy EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) z →
      Represented EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L)
        (InternalGraphSeedTerms.graphLeafBasis hZF hAC I G hG R C L) z
  evaluation_functional : ∀ A t s x y : Q,
    Eval EQ A t s x → Eval EQ A t s y → x = y
  ground_finite_evaluation : ∀ (R C L : M) (z : Q),
    InHierarchy EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) z →
      ∃ t b : M, ∃ s : Q,
        IsFiniteSequence E b (product hZF I (kappa hZF hAC)) ∧
        IsFiniteSequence EQ s (InternalGraphReadout.rowSet hZF hAC I G hG) ∧
        TupleImage EQ (InternalRowEnumeration.rowFunction hZF hAC I G hG) (j b) s ∧
        Eval EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) (j t) s z ∧
        ∀ w : Q,
          Eval EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) (j t) s w → w = z

theorem established : Established hZF hAC I G hG where
  previous := InternalTermExtension.established hZF hAC I G hG
  seed_reduced_representation := fun R C L _ hz =>
    InternalGraphSeedTerms.hierarchy_represented hZF hAC I G hG R C L hz
  evaluation_functional := fun _ _ _ _ _ hx hy => eval_unique hQ hx hy
  ground_finite_evaluation := fun R C L _ hz =>
    InternalGroundFiniteEvaluation.exists_unique_ground_finite_evaluation hZF hAC I G hG R C L hz

end FixedGeneric

theorem exists_finite_evaluation_extension [Countable M]
    (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    ∃ (G : Set (Condition hZF hAC I))
      (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G),
      Countable (Carrier (atomic hZF hAC I) G hG.filter) ∧ Established hZF hAC I G hG := by
  obtain ⟨G, hG⟩ := InternalManuscriptDecisions.exists_generic hZF hAC I
  exact ⟨G, hG, by infer_instance, established hZF hAC I G hG⟩

end Boffa.InternalFiniteEvaluationExtension
