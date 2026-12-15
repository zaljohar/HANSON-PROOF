import Boffa.InternalNameEvaluation
import Boffa.InternalGenericVertices
import Boffa.InternalGraphCopy
import Boffa.InternalWellOrderTransport

/-!
# The actual generic copy of a ground set-coded colored graph

The vertex family and its index map are actual full names. Their generic
values are a set and a bijection from the checked ground index set.
Internal Separation transports the actual edge and color sets along this
bijection; the colors remain checked ground objects. Restriction to any
ground subdomain gives an actual bijection onto its actual copied range.
The special combinatorial ground graph is not assumed to be constructed
by this general interface.
-/

namespace Boffa.InternalCopiedGraph

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFunctionRestrictions InternalWellOrdering
  InternalChoice InternalFullNameDecisions InternalGenericVertices
  GroundNameMap GenericQuotient InternalNameEvaluation

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def vertexSetName (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    Name hZF hAC I :=
  familyName hZF (vertexDefinable hZF hAC I)

noncomputable def copyName (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    Name hZF hAC I :=
  evaluationName hZF (topCondition hZF hAC I).property (vertexDefinable hZF hAC I)

section Interpretation

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "cl" => nameClass F G hG.filter
local notation "j" => InternalNoNewSubsets.embedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

/-- The derived check embedding, with no extra transport assumption. -/
noncomputable def initialEmbedding : InitialEmbedding E EQ :=
  InternalCheckTransport.checkEmbedding hZF (InternalManuscriptDecisions.forcing hZF hAC I)
    (orderGraph hZF hAC I) (order_representation hZF hAC I)
    (topCondition hZF hAC I) (le_topCondition hZF hAC I) G hG

noncomputable def vertexSet : Q := cl (vertexSetName hZF hAC I)

noncomputable def copyFunction : Q := cl (copyName hZF hAC I)

/-- Exact membership in the copied vertex set, for every quotient object. -/
theorem mem_vertexSet (z : Q) :
    EQ z (vertexSet hZF hAC I G hG) ↔
      ∃ x : M, E x I ∧ z = vertex hZF hAC I G hG x := by
  refine (mem_familyName hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) G hG (vertexDefinable hZF hAC I) z).trans ?_
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.val, x.property, hx⟩
  · rintro ⟨x, hx, hzx⟩
    exact ⟨⟨x, hx⟩, hzx⟩

theorem vertex_mem {x : M} (hx : E x I) :
    EQ (vertex hZF hAC I G hG x) (vertexSet hZF hAC I G hG) :=
  (mem_vertexSet hZF hAC I G hG _).mpr ⟨x, hx, rfl⟩

/-- The represented function graph contains precisely the intended pairs. -/
theorem mem_copyFunction (z : Q) :
    EQ z (copyFunction hZF hAC I G hG) ↔
      ∃ x : M, E x I ∧
        z = orderedPair hQ (j x) (vertex hZF hAC I G hG x) := by
  refine (mem_evaluationName hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) (topCondition hZF hAC I)
    (le_topCondition hZF hAC I) G hG (vertexDefinable hZF hAC I) z).trans ?_
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.val, x.property, hx⟩
  · rintro ⟨x, hx, hzx⟩
    exact ⟨⟨x, hx⟩, hzx⟩

theorem rel_copyFunction (a b : Q) :
    Rel EQ (copyFunction hZF hAC I G hG) a b ↔
      ∃ x : M, E x I ∧ a = j x ∧ b = vertex hZF hAC I G hG x := by
  rw [rel_iff_mem_orderedPair hQ, mem_copyFunction hZF hAC I G hG]
  apply exists_congr
  intro x
  rw [orderedPair_eq_iff hQ]

theorem copy_rel {x : M} (hx : E x I) :
    Rel EQ (copyFunction hZF hAC I G hG) (j x) (vertex hZF hAC I G hG x) :=
  (rel_copyFunction hZF hAC I G hG _ _).mpr ⟨x, hx, rfl, rfl⟩

theorem copy_function :
    IsFunction EQ (copyFunction hZF hAC I G hG) (j I) (vertexSet hZF hAC I G hG) := by
  let J := initialEmbedding hZF hAC I G hG
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := (mem_copyFunction hZF hAC I G hG z).mp hz
    exact ⟨j x, (J.mem_iff x I).mpr hx, vertex hZF hAC I G hG x,
      vertex_mem hZF hAC I G hG hx, (isOrderedPair_iff hQ _ _ _).mpr hzx⟩
  · exact evaluation_functional hZF (InternalManuscriptDecisions.forcing hZF hAC I)
      (orderGraph hZF hAC I) (order_representation hZF hAC I)
      (topCondition hZF hAC I) (le_topCondition hZF hAC I) G hG
      (vertexDefinable hZF hAC I)
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := J.members I a ha
    exact ⟨vertex hZF hAC I G hG x, copy_rel hZF hAC I G hG hx⟩

/-- The actual generic vertex assignment is an internal bijection. -/
theorem copy_bijection :
    IsBijection EQ (copyFunction hZF hAC I G hG) (j I) (vertexSet hZF hAC I G hG) := by
  refine ⟨⟨copy_function hZF hAC I G hG, ?_⟩, ?_⟩
  · intro a b z haz hbz
    obtain ⟨x, hx, rfl, hzx⟩ := (rel_copyFunction hZF hAC I G hG a z).mp haz
    obtain ⟨y, hy, rfl, hzy⟩ := (rel_copyFunction hZF hAC I G hG b z).mp hbz
    exact congrArg j ((vertex_eq_iff hZF hAC G hG hx hy).mp (hzx.symm.trans hzy))
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_vertexSet hZF hAC I G hG z).mp hz
    exact ⟨j x, copy_rel hZF hAC I G hG hx⟩

/-- The copied edge set is separated from the actual product of vertices. -/
noncomputable def copiedEdges (R : M) : Q :=
  InternalGraphCopy.edges hQ (copyFunction hZF hAC I G hG) (j R)
    (vertexSet hZF hAC I G hG)

/-- The color codomain remains the checked ground color set. -/
noncomputable def copiedColors (C L : M) : Q :=
  InternalGraphCopy.colors hQ (copyFunction hZF hAC I G hG) (j C)
    (vertexSet hZF hAC I G hG) (j L)

noncomputable def copiedGraph (R C L : M) : Q :=
  InternalGraphCopy.graphCode hQ (vertexSet hZF hAC I G hG)
    (copiedEdges hZF hAC I G hG R) (copiedColors hZF hAC I G hG C L)

theorem copied_edges_relation (R : M) :
    IsRelation EQ (copiedEdges hZF hAC I G hG R)
      (vertexSet hZF hAC I G hG) (vertexSet hZF hAC I G hG) :=
  InternalGraphCopy.edges_relation hQ _ _ _

theorem copied_colors_relation (C L : M) :
    IsRelation EQ (copiedColors hZF hAC I G hG C L)
      (vertexSet hZF hAC I G hG) (j L) :=
  InternalGraphCopy.colors_relation hQ _ _ _ _

theorem copied_colors_function {C L : M} (hC : IsFunction E C I L) :
    IsFunction EQ (copiedColors hZF hAC I G hG C L)
      (vertexSet hZF hAC I G hG) (j L) :=
  InternalGraphCopy.colors_function hQ (copy_bijection hZF hAC I G hG)
    ((initialEmbedding hZF hAC I G hG).map_function hZF hQ hC)

/-- All old edges are preserved and reflected at the actual copied vertices. -/
theorem copied_edge_iff (R : M) {x y : M} (hx : E x I) (hy : E y I) :
    Rel EQ (copiedEdges hZF hAC I G hG R)
      (vertex hZF hAC I G hG x) (vertex hZF hAC I G hG y) ↔ Rel E R x y :=
  (InternalGraphCopy.edge_preserved hQ (copy_bijection hZF hAC I G hG).1 (j R)
    (copy_rel hZF hAC I G hG hx) (copy_rel hZF hAC I G hG hy)).trans
    ((initialEmbedding hZF hAC I G hG).rel_iff hZF hQ R x y)

/-- Vertex colors are the original ground colors, under the check embedding. -/
theorem copied_color_iff {C L : M} (hC : IsRelation E C I L)
    {x : M} (hx : E x I) (c : M) :
    Rel EQ (copiedColors hZF hAC I G hG C L)
      (vertex hZF hAC I G hG x) (j c) ↔ Rel E C x c :=
  (InternalGraphCopy.color_preserved hQ (copy_bijection hZF hAC I G hG).1
    ((initialEmbedding hZF hAC I G hG).map_relation hZF hQ hC)
    (copy_rel hZF hAC I G hG hx) (j c)).trans
    ((initialEmbedding hZF hAC I G hG).rel_iff hZF hQ C x c)

/-- There are no additional color objects in the copied color relation. -/
theorem copied_color_old (C L : M) {a c : Q}
    (hac : Rel EQ (copiedColors hZF hAC I G hG C L) a c) :
    ∃ d : M, E d L ∧ c = j d :=
  (initialEmbedding hZF hAC I G hG).members L c
    (rel_typed hQ (copied_colors_relation hZF hAC I G hG C L) hac).2

/-- The actual graph restricted to a checked ground subdomain. -/
noncomputable def subcopyFunction (U : M) : Q :=
  restrict hQ (copyFunction hZF hAC I G hG) (j U)

/-- The copied subdomain is the actual range of the actual restriction. -/
noncomputable def subvertexSet (U : M) : Q :=
  range hQ (subcopyFunction hZF hAC I G hG U) (vertexSet hZF hAC I G hG)

theorem rel_subcopyFunction {U : M} (hU : Subset E U I) (a b : Q) :
    Rel EQ (subcopyFunction hZF hAC I G hG U) a b ↔
      ∃ x : M, E x U ∧ a = j x ∧ b = vertex hZF hAC I G hG x := by
  rw [subcopyFunction, rel_restrict hQ, rel_copyFunction hZF hAC I G hG]
  constructor
  · rintro ⟨⟨x, _, rfl, hb⟩, hxU⟩
    exact ⟨x, ((initialEmbedding hZF hAC I G hG).mem_iff x U).mp hxU, rfl, hb⟩
  · rintro ⟨x, hx, rfl, hb⟩
    exact ⟨⟨x, hU x hx, rfl, hb⟩,
      ((initialEmbedding hZF hAC I G hG).mem_iff x U).mpr hx⟩

theorem subcopy_injection {U : M} (hU : Subset E U I) :
    IsInjection EQ (subcopyFunction hZF hAC I G hG U)
      (j U) (vertexSet hZF hAC I G hG) := by
  have hcopy := (copy_bijection hZF hAC I G hG).1
  refine ⟨restrict_function hQ hcopy.1
    (((initialEmbedding hZF hAC I G hG).subset_iff U I).mpr hU), ?_⟩
  intro a b z haz hbz
  exact hcopy.2 a b z ((rel_restrict hQ _ _ a z).mp haz).1
    ((rel_restrict hQ _ _ b z).mp hbz).1

/-- The restricted function is bijective onto the constructed copied subdomain. -/
theorem subcopy_bijection {U : M} (hU : Subset E U I) :
    IsBijection EQ (subcopyFunction hZF hAC I G hG U)
      (j U) (subvertexSet hZF hAC I G hG U) :=
  InternalWellOrderTransport.injection_bijection_to_range hQ
    (subcopy_injection hZF hAC I G hG hU)

theorem mem_subvertexSet {U : M} (hU : Subset E U I) (z : Q) :
    EQ z (subvertexSet hZF hAC I G hG U) ↔
      ∃ x : M, E x U ∧ z = vertex hZF hAC I G hG x := by
  change EQ z (range hQ _ _) ↔ _
  rw [isRange_range hQ (subcopy_injection hZF hAC I G hG hU).1.1.1 z]
  constructor
  · rintro ⟨a, haz⟩
    obtain ⟨x, hx, _, hzx⟩ := (rel_subcopyFunction hZF hAC I G hG hU a z).mp haz
    exact ⟨x, hx, hzx⟩
  · rintro ⟨x, hx, hzx⟩
    exact ⟨j x, (rel_subcopyFunction hZF hAC I G hG hU _ _).mpr ⟨x, hx, rfl, hzx⟩⟩

theorem subvertexSet_subset (U : M) :
    Subset EQ (subvertexSet hZF hAC I G hG U) (vertexSet hZF hAC I G hG) :=
  range_subset hQ _ _

end Interpretation

end Boffa.InternalCopiedGraph
