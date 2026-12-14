import Boffa.InternalSatisfactionExtension
import Boffa.InternalOldTermRepresentation
import Boffa.InternalGraphSeedCover
import Boffa.InternalRowTupleRecovery
import Boffa.InternalFiniteRangeFamily
import Boffa.InternalFiniteRangeFilter

/-!
# Simultaneous term representation and row-index recovery

Every field is established in the same concrete manuscript forcing
quotient and for the same generic and check embedding. Actual internal
finite programs, evaluations, seed tables, row-index tuples, and range
constructions are retained. No representation or finite-assembly premise
is supplied by a caller of `established`.

The representation still uses a finite table over TC({A}) with an empty
default. The separate graph-seed decomposition and row-tuple recovery do
not by themselves reduce that table to old data and generic rows. The
remaining concrete symmetry and finite-stabilizer arguments, full Lemma 2,
and the final consistency interpretation are not fields of this record.
-/

namespace Boffa.InternalTermExtension

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalFullNameDecisions InternalNoNewSubsets
  InternalRankReservoir InternalWellOrdering
  InternalFiniteSequences InternalTransitiveClosure InternalConstructibleClass
  InternalTermRepresentability InternalTupleTransport GenericQuotient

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

/-- A bundle of proved consequences, not a list of construction assumptions. -/
structure Established : Prop where
  previous : InternalSatisfactionExtension.Established hZF hAC I G hG
  term_evaluation_unique : ∀ A B p n : Q,
    InternalTermInstructions.IsProgram EQ B p n →
      ∃! f : Q, InternalTermEvaluation.IsEvaluation EQ A B p n f
  term_representation : ∀ A x : Q,
    InHierarchy EQ A x ↔ HasTerm EQ A (transitiveClosure hQ (singleton hQ A)) x
  prefix_representation : ∀ A x : Q,
    InHierarchy EQ A x ↔ Represented EQ A (transitiveClosure hQ (singleton hQ A)) x
  ground_term_representation : ∀ A x : Q,
    InHierarchy EQ A x ↔ InternalOldTermRepresentation.HasOldProgram hZF hAC I G hG A x
  program_groundness : ∀ (B : M) (t n : Q),
    InternalTermInstructions.IsProgram EQ (j B) t n →
      ∃ p m : M, t = j p ∧ n = j m ∧ InternalTermInstructions.IsProgram E B p m
  row_enumeration : IsBijection EQ (InternalRowEnumeration.rowFunction hZF hAC I G hG)
    (j (product hZF I (kappa hZF hAC))) (InternalGraphReadout.rowSet hZF hAC I G hG)
  ground_row_indices : ∀ s : Q,
    IsFiniteSequence EQ s (InternalGraphReadout.rowSet hZF hAC I G hG) →
      ∃! b : M, IsFiniteSequence E b (product hZF I (kappa hZF hAC)) ∧
        TupleImage EQ (InternalRowEnumeration.rowFunction hZF hAC I G hG) (j b) s
  graph_seed_cover : ∀ R C L : M,
    Subset EQ
      (transitiveClosure hQ (singleton hQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L)))
      (InternalGraphSeedCover.cover hQ (j (InternalGraphSeedCover.oldData hZF hAC L))
        (InternalCopiedGraph.vertexSet hZF hAC I G hG)
        (InternalCopiedGraph.copiedEdges hZF hAC I G hG R)
        (InternalCopiedGraph.copiedColors hZF hAC I G hG C L))
  finite_family_range : ∀ A s : Q,
    IsFiniteSequence EQ s (finiteSequences hQ A) →
      ∃ h : Q, IsFiniteSequence EQ h A ∧ ∀ x : Q,
        InternalFiniteRangeUnion.InRange EQ h x ↔ InternalFiniteRangeFamily.FamilyRange EQ s x
  finite_range_filter : ∀ V A c : Q, IsFiniteSequence EQ c A →
    ∃ h : Q, IsFiniteSequence EQ h V ∧ ∀ x : Q,
      InternalFiniteRangeUnion.InRange EQ h x ↔
        InternalFiniteRangeUnion.InRange EQ c x ∧ EQ x V

theorem established : Established hZF hAC I G hG where
  previous := InternalSatisfactionExtension.established hZF hAC I G hG
  term_evaluation_unique := fun A _ _ _ hp => InternalTermEvaluation.exists_unique_evaluation hQ A hp
  term_representation := InternalTermClosure.inHierarchy_iff_hasTerm hQ
  prefix_representation := InternalTermClosure.inHierarchy_iff_represented hQ
  ground_term_representation := InternalOldTermRepresentation.inHierarchy_iff_hasOldProgram
    hZF hAC I G hG
  program_groundness := fun B t n ht =>
    InternalTermCodePreservation.no_new_programs hZF hAC I B G hG t n ht
  row_enumeration := InternalRowEnumeration.row_bijection hZF hAC I G hG
  ground_row_indices := fun _ hs => InternalRowTupleRecovery.exists_unique_ground_indices
    hZF hAC I G hG hs
  graph_seed_cover := InternalGraphSeedCover.actual_seed_subset_cover hZF hAC I G hG
  finite_family_range := fun _ _ hs => InternalFiniteRangeFamily.exists_range_union_family hQ hs
  finite_range_filter := fun V _ _ hc => InternalFiniteRangeFilter.exists_range_filter hQ V hc

/-- The concrete copied graph is an instance of the exact representation. -/
theorem copied_graph_ground_program (R C L : M) {x : Q}
    (hx : InHierarchy EQ (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) x) :
    InternalOldTermRepresentation.HasOldProgram hZF hAC I G hG
      (InternalCopiedGraph.copiedGraph hZF hAC I G hG R C L) x :=
  InternalOldTermRepresentation.hasOldProgram_of_inHierarchy hZF hAC I G hG hx

end FixedGeneric

/-- One generic witnesses the preceding extension fields and every new
term and row construction in one countable actual full-name quotient. -/
theorem exists_term_extension [Countable M] (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    ∃ (G : Set (Condition hZF hAC I))
      (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G),
      Countable (Carrier (atomic hZF hAC I) G hG.filter) ∧ Established hZF hAC I G hG := by
  obtain ⟨G, hG⟩ := InternalManuscriptDecisions.exists_generic hZF hAC I
  exact ⟨G, hG, by infer_instance, established hZF hAC I G hG⟩

end Boffa.InternalTermExtension
