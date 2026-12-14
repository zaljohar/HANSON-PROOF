import Boffa.InternalGraphSeedTerms
import Boffa.InternalGroundSeedTables
import Boffa.InternalPackedTermEvaluation
import Boffa.InternalTermRecoding
import Boffa.InternalTermCodePreservation

/-!
# Ground finite evaluation for the concrete copied-graph hierarchy

Each hierarchy member is the unique value of one fixed four-argument
standard evaluator with the copied graph, a ground packed code, and an
actual finite tuple of generic rows. The complete row-index tuple is
ground. All finite objects and lengths are internal, including externally
nonstandard lengths. This does not yet instantiate forcing symmetries,
displacement, finite stabilizers, or the consistency interpretation.
-/

namespace Boffa.InternalGroundFiniteEvaluation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalChoice InternalRankReservoir InternalFullNameDecisions
  InternalNoNewSubsets InternalGroundFunctionPreservation InternalFiniteSequences
  InternalGraphSeedTerms InternalConstructibleClass InternalPackedTermEvaluation
  InternalTupleTransport GenericQuotient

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
local notation "J" => groundEmbedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

/-- Absorb the recoding default into one explicitly larger old set. -/
theorem recoding_bound_subset (A Rows : Q) (O : M) :
    Subset EQ (insert hQ (empty hQ) (leafBasis hQ A (j O) Rows))
      (insert hQ A (binaryUnion hQ (j (insert hZF (empty hZF) O)) Rows)) := by
  have hOO : Subset E O (insert hZF (empty hZF) O) :=
    fun x hx => (mem_insert hZF x (empty hZF) O).mpr (Or.inr hx)
  have he : EQ (empty hQ) (j (insert hZF (empty hZF) O)) := by
    rw [← InitialEmbedding.map_empty J hZF hQ]
    exact (InitialEmbedding.mem_iff J _ _).mpr
      ((mem_insert hZF (empty hZF) (empty hZF) O).mpr (Or.inl rfl))
  intro x hx
  rcases (mem_insert hQ x (empty hQ) (leafBasis hQ A (j O) Rows)).mp hx with rfl | hx
  · exact (mem_insert hQ _ A _).mpr (Or.inr
      ((mem_binaryUnion hQ _ _ Rows).mpr (Or.inl he)))
  · rcases (mem_leafBasis hQ A (j O) Rows x).mp hx with hx | hx | hx
    · exact (mem_insert hQ x A _).mpr (Or.inl hx)
    · exact (mem_insert hQ x A _).mpr (Or.inr
        ((mem_binaryUnion hQ x _ Rows).mpr
          (Or.inl ((InitialEmbedding.subset_iff J O _).mpr hOO x hx))))
    · exact (mem_insert hQ x A _).mpr (Or.inr
        ((mem_binaryUnion hQ x _ Rows).mpr (Or.inr hx)))

theorem checked_pack (p m k c : M) :
    j (pack hZF p m k c) = pack hQ (j p) (j m) (j k) (j c) := by
  change J (pack hZF p m k c) = pack hQ (J p) (J m) (J k) (J c)
  simp only [pack, InitialEmbedding.map_orderedPair J hZF hQ]

/-- All nongeneric data are ground; the actual row tuple is explicit. -/
theorem exists_ground_finite_evaluation (R C L : M) {z : Q}
    (hz : InHierarchy EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) z) :
    ∃ t b : M, ∃ s : Q,
      IsFiniteSequence E b (product hZF I (kappa hZF hAC)) ∧
      IsFiniteSequence EQ s (InternalGraphReadout.rowSet hZF hAC I G hG) ∧
      TupleImage EQ (InternalRowEnumeration.rowFunction hZF hAC I G hG) (j b) s ∧
      Eval EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) (j t) s z := by
  let A := InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L
  let O := InternalGraphSeedCover.oldData hZF hAC L
  let Rows := InternalGraphReadout.rowSet hZF hAC I G hG
  obtain ⟨p, n, i, hnode⟩ := hierarchy_hasTerm hZF hAC I G hG R C L hz
  have hi := InternalTermEvaluation.nodeValue_typed hQ hnode
  obtain ⟨t, v, ht, hv, hvalue⟩ := InternalTermRecoding.exists_parameterized_nodeValue hQ hnode
  have hv' : IsFunction EQ v n
      (insert hQ A (binaryUnion hQ (j (insert hZF (empty hZF) O)) Rows)) :=
    ⟨partialFunction_mono hv.1 (fun _ h => h)
      (recoding_bound_subset hZF hAC I G hG A Rows O), hv.2⟩
  obtain ⟨c, b, s, _, hb, hs, _, hrows, hdecode⟩ :=
    InternalGroundSeedTables.exists_ground_coding hZF hAC I G hG
      (insert hZF (empty hZF) O) ht.1 hv'
  obtain ⟨p', m, htp, hnm, _⟩ :=
    InternalTermCodePreservation.no_new_natural_programs hZF hAC I G hG t n ht
  have him : EQ i (j m) := hnm ▸ hi
  obtain ⟨k, _, hik⟩ := InitialEmbedding.members J m i him
  change i = j k at hik
  have heval := eval_of_nodeValue hQ hdecode hvalue
  rw [htp, hnm, hik, ← checked_pack hZF hAC I G hG p' m k c] at heval
  exact ⟨pack hZF p' m k c, b, s, hb, hs, hrows, heval⟩

/-- Unique evaluation is proved; no selected invariant name is assumed. -/
theorem exists_unique_ground_finite_evaluation (R C L : M) {z : Q}
    (hz : InHierarchy EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) z) :
    ∃ t b : M, ∃ s : Q,
      IsFiniteSequence E b (product hZF I (kappa hZF hAC)) ∧
      IsFiniteSequence EQ s (InternalGraphReadout.rowSet hZF hAC I G hG) ∧
      TupleImage EQ (InternalRowEnumeration.rowFunction hZF hAC I G hG) (j b) s ∧
      Eval EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) (j t) s z ∧
      ∀ w : Q,
        Eval EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) (j t) s w → w = z := by
  obtain ⟨t, b, s, hb, hs, hrows, heval⟩ :=
    exists_ground_finite_evaluation hZF hAC I G hG R C L hz
  exact ⟨t, b, s, hb, hs, hrows, heval, fun _ hw => eval_unique hQ hw heval⟩

end FixedGeneric

end Boffa.InternalGroundFiniteEvaluation
