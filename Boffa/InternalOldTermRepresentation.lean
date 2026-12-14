import Boffa.InternalTermClosure
import Boffa.InternalTermRecoding
import Boffa.InternalTermCodePreservation

/-!
# Ground symbolic programs with actual finite seed tables

Every member of the concrete hierarchy in the manuscript quotient has
one ground symbolic program, a ground internal finite length and output
position, and one actual finite table of seed values. Conversely, every
such represented output belongs to the hierarchy. The table is allowed
to contain the empty set in addition to TC({A}), because non-leaf program
nodes use that harmless default in the recoding table.

This exact characterization does not assert that the seed table is old,
has been reduced to generic rows, or already has finite support.
-/

namespace Boffa.InternalOldTermRepresentation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalFullNameDecisions InternalNoNewSubsets
  InternalGroundFunctionPreservation
  InternalFiniteSequences InternalTransitiveClosure InternalConstructibleClass
  GenericQuotient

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

noncomputable def seedTableBound (A : Q) : Q :=
  insert hQ (empty hQ) (transitiveClosure hQ (singleton hQ A))

def HasOldProgram (A x : Q) : Prop :=
  ∃ p m k : M, InternalTermInstructions.IsProgram E m p m ∧ E k m ∧
    ∃ v : Q, IsFunction EQ v (j m) (seedTableBound hZF hAC I G hG A) ∧
      InternalParameterizedTerms.NodeValue EQ A (seedTableBound hZF hAC I G hG A)
        (j m) v (j p) (j m) (j k) x

/-- Groundness of the whole symbolic graph follows from the actual range
bound and finite-sequence preservation, not from an external finite list. -/
theorem hasOldProgram_of_inHierarchy {A x : Q} (hx : InHierarchy EQ A x) :
    HasOldProgram hZF hAC I G hG A x := by
  obtain ⟨p, n, i, hnode⟩ :=
    (InternalTermClosure.inHierarchy_iff_hasTerm hQ A x).mp hx
  have hi := InternalTermEvaluation.nodeValue_typed hQ hnode
  obtain ⟨t, v, ht, hv, hxv⟩ := InternalTermRecoding.exists_parameterized_nodeValue hQ hnode
  obtain ⟨p', m, htp, hnm, _⟩ :=
    InternalTermCodePreservation.no_new_natural_programs hZF hAC I G hG t n ht
  have him : EQ i (j m) := hnm ▸ hi
  obtain ⟨k, hkm, hik⟩ := InitialEmbedding.members J m i him
  rw [htp, hnm, hik] at hxv
  rw [hnm] at hv
  have hvalid : InternalTermInstructions.IsProgram EQ (j m) (j p') (j m) := by
    obtain ⟨f, hf, _⟩ := hxv
    exact hf.2.1
  exact ⟨p', m, k, (InitialEmbedding.term_program_iff J hZF hQ m p' m).mp hvalid,
    hkm, v, hv, hxv⟩

theorem inHierarchy_of_hasOldProgram {A x : Q}
    (hx : HasOldProgram hZF hAC I G hG A x) : InHierarchy EQ A x := by
  obtain ⟨p, m, k, _, _, v, _, f, hf, hfx⟩ := hx
  obtain ⟨q, _, hqf⟩ := hf.2.2
  apply InternalTermClosure.inHierarchy_of_nodeValue hQ (B := seedTableBound hZF hAC I G hG A)
    (p := q) (n := j m) (i := j k) (by
      intro b hb
      rcases (mem_insert hQ b (empty hQ)
        (transitiveClosure hQ (singleton hQ A))).mp hb with h | h
      · exact h ▸ InternalConstructibleClass.empty_mem hQ A
      · exact mem_of_level (InternalSatisfactionHierarchy.isLevel_zero hQ A) h)
  exact ⟨f, hqf, hfx⟩

/-- Exact characterization; the finite table remains a quotient object. -/
theorem inHierarchy_iff_hasOldProgram (A x : Q) :
    InHierarchy EQ A x ↔ HasOldProgram hZF hAC I G hG A x :=
  ⟨hasOldProgram_of_inHierarchy hZF hAC I G hG,
    inHierarchy_of_hasOldProgram hZF hAC I G hG⟩

/-- An explicit endpoint exposing all ground data and the actual table. -/
theorem exists_ground_program {A x : Q} (hx : InHierarchy EQ A x) :
    ∃ p m k : M, InternalTermInstructions.IsProgram E m p m ∧ E k m ∧
      ∃ v : Q, IsFunction EQ v (j m) (seedTableBound hZF hAC I G hG A) ∧
        InternalParameterizedTerms.NodeValue EQ A (seedTableBound hZF hAC I G hG A)
          (j m) v (j p) (j m) (j k) x :=
  hasOldProgram_of_inHierarchy hZF hAC I G hG hx

end FixedGeneric

end Boffa.InternalOldTermRepresentation
