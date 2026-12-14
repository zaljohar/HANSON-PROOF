import Boffa.InternalGraphSeedCover
import Boffa.InternalTermStandardDefinitions
import Boffa.InternalBoundedProjections
import Boffa.InternalBoundedRecovery

/-!
# Term representation with old data and generic-row leaves

The graph's transitive-closure seed is represented using only the graph
itself, old ordinal/color data, and generic rows as literal leaves. Pair,
projection and unique-container readouts are represented by the existing
F instructions, using their bounded standard definitions inside an actual
transitive hierarchy stage.

Pair closure is used only for inputs known to be in the hierarchy. The
four-layer cover may contain irrelevant old objects outside the hierarchy;
the induction explicitly guards its conclusion by hierarchy membership.
The result therefore does not rely on an invalid unrestricted closure
claim for arbitrary seed carriers.
-/

namespace Boffa.InternalGraphSeedTerms

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalRankReservoir InternalFullNameDecisions InternalGenericRows
  InternalGenericVertices InternalCopiedGraph InternalGraphReadout InternalGraphSeedCover
  InternalTransitiveClosure InternalConstructibleClass InternalTermRepresentability
  GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def leafBasis (hZF : ZFModel E) (A O R : M) : M :=
  insert hZF A (binaryUnion hZF O R)

theorem mem_leafBasis (hZF : ZFModel E) (A O R x : M) :
    E x (leafBasis hZF A O R) ↔ x = A ∨ E x O ∨ E x R := by
  simp only [leafBasis, mem_insert, mem_binaryUnion]

/-- Guarded induction over the fixed standard number of coding layers. -/
theorem represented_pair_layer (hZF : ZFModel E) {A B S : M}
    (hbase : ∀ x : M, E x S → Represented E A B x) (n : ℕ) :
    ∀ x : M, E x (layer hZF S n) → InHierarchy E A x → Represented E A B x := by
  induction n with
  | zero => exact fun x hx _ => hbase x hx
  | succ n ih =>
    intro x hx hclass
    rcases (mem_inflate hZF _ x).mp hx with hx | ⟨a, b, ha, hb, rfl⟩
    · exact ih x hx hclass
    · have haClass := mem_of_mem hZF hclass ((mem_pair hZF a a b).mpr (Or.inl rfl))
      have hbClass := mem_of_mem hZF hclass ((mem_pair hZF b a b).mpr (Or.inr rfl))
      exact InternalTermStandardDefinitions.represented_pair hZF haClass hbClass
        (ih a ha haClass) (ih b hb hbClass)

/-- Fixed-formula hierarchy induction needs only representation of the
actual zero-stage members, not inclusion of that stage in the leaf set. -/
theorem represented_of_seed_representation (hZF : ZFModel E) (A B : M)
    (hseed : ∀ x : M, E x (transitiveClosure hZF (singleton hZF A)) → Represented E A B x)
    {x : M} (hx : InHierarchy E A x) : Represented E A B x := by
  have h := InternalHierarchyInduction.of_inHierarchy hZF representedPredicate
    (extend A (extend B Fin.elim0)) A (by
      intro z hz
      exact (realize_representedPredicate E _).mpr (hseed z hz))
    (by
      intro α V e s z hV he hs hparams hz
      apply (realize_representedPredicate E _).mpr
      exact InternalTermClosure.represented_value hZF
        (InternalSatisfactionHierarchy.isOrdinal_of_isLevel hV) he hs
        (fun i y hiy => (realize_representedPredicate E _).mp (hparams i y hiy)) hz) hx
  exact (realize_representedPredicate E _).mp h

section ActualCopy

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => InternalNoNewSubsets.embedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

noncomputable def graphLeafBasis (R C L : M) : Q :=
  leafBasis hQ (copiedGraph hZF hAC I G hG R C L)
    (j (oldData hZF hAC L)) (rowSet hZF hAC I G hG)

theorem seed_represented (R C L : M) :
    ∀ z : Q,
      EQ z (transitiveClosure hQ (singleton hQ (copiedGraph hZF hAC I G hG R C L))) →
        Represented EQ (copiedGraph hZF hAC I G hG R C L)
          (graphLeafBasis hZF hAC I G hG R C L) z := by
  let A := copiedGraph hZF hAC I G hG R C L
  let B := graphLeafBasis hZF hAC I G hG R C L
  have hAClass : InHierarchy EQ A A := seed_mem hQ A
  have hA : Represented EQ A B A := InternalTermClosure.represented_seed hQ A
    ((mem_leafBasis hQ A _ _ A).mpr (Or.inl rfl))
  have hVClass : InHierarchy EQ A (vertexSet hZF hAC I G hG) := by
    simpa only [A, graph_first] using
      (InternalBoundedProjections.project_inHierarchy hQ (right := false) hAClass)
  have hV : Represented EQ A B (vertexSet hZF hAC I G hG) := by
    simpa only [A, graph_first] using
      (InternalBoundedProjections.represented_project hQ (right := false) hAClass hA)
  have hTailClass := InternalBoundedProjections.project_inHierarchy hQ (right := true) hAClass
  have hTail := InternalBoundedProjections.represented_project hQ (right := true) hAClass hA
  have hR : Represented EQ A B (copiedEdges hZF hAC I G hG R) := by
    simpa only [A, graph_edges] using
      (InternalBoundedProjections.represented_project hQ (right := false) hTailClass hTail)
  have hC : Represented EQ A B (copiedColors hZF hAC I G hG C L) := by
    simpa only [A, graph_colors] using
      (InternalBoundedProjections.represented_project hQ (right := true) hTailClass hTail)
  have hrow : ∀ r : Q, EQ r (rowSet hZF hAC I G hG) → Represented EQ A B r := by
    intro r hr
    exact InternalTermClosure.represented_seed hQ A
      ((mem_leafBasis hQ A _ _ r).mpr (Or.inr (Or.inr hr)))
  have hv : ∀ v : Q, EQ v (vertexSet hZF hAC I G hG) → Represented EQ A B v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := (mem_vertexSet hZF hAC I G hG v).mp hv
    obtain ⟨r, hr⟩ := vertex_nonempty hZF hAC I G hG x
    obtain ⟨i, hi, rfl⟩ := (member_vertex hZF hAC I G hG x r).mp hr
    have hrClass := mem_of_mem hQ (mem_of_mem hQ hVClass
      (vertex_mem hZF hAC I G hG hx)) (row_mem_vertex hZF hAC I G hG x hi)
    have hrRep := hrow _ ((mem_rowSet hZF hAC I G hG _).mpr ⟨x, i, hx, hi, rfl⟩)
    have hprojClass : InHierarchy EQ A (project hQ false A) := by
      simpa only [A, graph_first] using hVClass
    have hprojRep : Represented EQ A B (project hQ false A) := by
      simpa only [A, graph_first] using hV
    have hvRep := InternalBoundedRecovery.represented_recover hQ
      (p := A) (r := row hZF hAC I G hG x i) hprojClass hrClass hprojRep hrRep
    simpa only [A, recover_row hZF hAC I G hG R C L hx hi] using hvRep
  have hbase : ∀ z : Q, EQ z (base hQ (j (oldData hZF hAC L))
      (vertexSet hZF hAC I G hG) (copiedEdges hZF hAC I G hG R)
      (copiedColors hZF hAC I G hG C L)) → Represented EQ A B z := by
    intro z hz
    rcases (mem_base hQ _ _ _ _ z).mp hz with hz | hz | hz | rfl | rfl | rfl
    · exact InternalTermClosure.represented_seed hQ A
        ((mem_leafBasis hQ A _ _ z).mpr (Or.inr (Or.inl hz)))
    · exact hrow z hz
    · exact hv z hz
    · exact hV
    · exact hR
    · exact hC
  intro z hz
  exact represented_pair_layer hQ hbase 4 z
    (actual_seed_subset_cover hZF hAC I G hG R C L z hz)
    (mem_of_level (InternalSatisfactionHierarchy.isLevel_zero hQ A) hz)

/-- Every hierarchy member has an actual program using only the graph,
old ordinal/color constituents, and generic rows as literal leaves. -/
theorem hierarchy_represented (R C L : M) {z : Q}
    (hz : InHierarchy EQ (copiedGraph hZF hAC I G hG R C L) z) :
    Represented EQ (copiedGraph hZF hAC I G hG R C L)
      (graphLeafBasis hZF hAC I G hG R C L) z :=
  represented_of_seed_representation hQ _ _ (seed_represented hZF hAC I G hG R C L) hz

theorem hierarchy_hasTerm (R C L : M) {z : Q}
    (hz : InHierarchy EQ (copiedGraph hZF hAC I G hG R C L) z) :
    HasTerm EQ (copiedGraph hZF hAC I G hG R C L)
      (graphLeafBasis hZF hAC I G hG R C L) z :=
  represented_hasTerm hQ (hierarchy_represented hZF hAC I G hG R C L hz)

end ActualCopy

end Boffa.InternalGraphSeedTerms
