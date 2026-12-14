import Boffa.InternalTupleDomains
import Boffa.InternalCopiedGraph

/-! The manuscript's neighborhood map in the same inner hierarchy used
for the Boffa shift. Its separating witnesses descend from the actual
ground graph through the full-name copy into the hierarchy. -/
namespace Boffa.InternalCopiedNeighborhoodCode

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalNeighborhoodCode
  InternalTupleDomains InternalSequenceOrder InternalColors InternalOrderTypes InternalOmegaSquared
  InternalConstructibleClass InternalHierarchyZF InternalCopiedGraph InternalGenericVertices
  InternalChoice InternalFullNameDecisions InternalNoNewSubsets GenericQuotient SequenceCompactness

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E) (hc : Choice E) (I R T C : M)
  (G : Set (Condition hz hc I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hz hc I) G)

local notation "F" => atomic hz hc I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hz hc I G hG
local notation "j" => initialEmbedding hz hc I G hG
local notation "v" => InternalGenericVertices.vertex hz hc I G hG
local notation "A" => copiedGraph hz hc I G hG R T C
local notation "N" => Inner EQ A
local notation "EN" => innerMem EQ A
local notation "hN" => zfModel hQ A
local notation "VQ" => vertexSet hz hc I G hG
local notation "RQ" => copiedEdges hz hc I G hG R
local notation "TQ" => copiedColors hz hc I G hG T C

noncomputable def vertexSetInner : N := ⟨VQ,(graph_components hQ VQ RQ TQ).1⟩
noncomputable def edgesInner : N := ⟨RQ,(graph_components hQ VQ RQ TQ).2.1⟩
noncomputable def colorsInner : N := ⟨TQ,(graph_components hQ VQ RQ TQ).2.2⟩
noncomputable def seedInner : N := ⟨A,seed_mem hQ A⟩

local notation "V" => vertexSetInner hz hc I R T C G hG
local notation "Rₙ" => edgesInner hz hc I R T C G hG
local notation "Tₙ" => colorsInner hz hc I R T C G hG
local notation "Aₙ" => seedInner hz hc I R T C G hG

theorem seedInner_eq : Aₙ = InternalGraphCopy.graphCode hN V Rₙ Tₙ := by
  apply (hierarchyInclusion hQ A).injective
  unfold InternalGraphCopy.graphCode
  rw [InitialEmbedding.map_orderedPair _ hN hQ,InitialEmbedding.map_orderedPair _ hN hQ]
  rfl

theorem old_sequence_inHierarchy (data : GraphData E I R T C) {s : M}
    (hs : IsFunction E s (omega hz) (omega hz)) (hsi : Increasing E s) :
    InHierarchy EQ A (embedding hz hc I G hG s) := by
  obtain ⟨g,f,hg,hC,_,hT,K⟩ := canonical_graph hz data
  have hcolor : E (orderedPair hz s (empty hz)) C := hC.symm ▸ empty_payload hz hg hs hsi
  obtain ⟨x,hx⟩ := every_color_occurs K hcolor
  have hxI : E x I := ((rel_colorGraph hz I C x _).mp hx).1
  have typed : IsRelation E T I C := hT.symm ▸ graph_relation hz _ _ _ _
  have hcopied := (copied_color_iff hz hc I G hG typed hxI _).mpr (hT.symm ▸ hx)
  have hmem := (rel_components hQ (colorsInner hz hc I R T C G hG).property hcopied).2
  have hpair : IsOrderedPair EQ (j (orderedPair hz s (empty hz))) (j s) (j (empty hz)) :=
    ((j).orderedPair_iff hz hQ _ _ _).mpr ((isOrderedPair_iff hz _ _ _).mpr rfl)
  exact (pair_components hQ hmem hpair).1

theorem indexed_copy_iff (typed : IsRelation E T I C) {x s : M} (hx : E x I) :
    Indexed EQ TQ (v x) (j s) ↔ Indexed E T x s := by
  constructor
  · rintro ⟨c,d,hc',hp⟩
    obtain ⟨c',_,rfl⟩ := copied_color_old hz hc I G hG T C hc'
    obtain ⟨s',d',es,rfl,hp'⟩ := (j).orderedPair_components_preimage hz hQ hp
    have eq := (j).injective es
    subst s'
    exact ⟨c',d',(copied_color_iff hz hc I G hG typed hx c').mp hc',hp'⟩
  · rintro ⟨c,d,hc',hp⟩
    exact ⟨j c,j d,(copied_color_iff hz hc I G hG typed hx c).mpr hc',
      ((j).orderedPair_iff hz hQ c s d).mpr hp⟩

theorem inDomain_copy_iff (typed : IsRelation E T I C) {x s : M} (hx : E x I) :
    InDomain EQ TQ (v x) (j s) ↔ InDomain E T x s := by
  constructor
  · rintro ⟨r,⟨c,d,hc',hp⟩,hle⟩
    obtain ⟨c',_,rfl⟩ := copied_color_old hz hc I G hG T C hc'
    obtain ⟨a,b,rfl,rfl,hp'⟩ := (j).orderedPair_components_preimage hz hQ hp
    exact ⟨a,⟨c',b,(copied_color_iff hz hc I G hG typed hx c').mp hc',hp'⟩,
      (pointwise_iff j hz hQ a s).mp hle⟩
  · rintro ⟨r,hr,hle⟩
    exact ⟨j r,(indexed_copy_iff hz hc I T C G hG typed hx).mpr hr,
      (pointwise_iff j hz hQ r s).mpr hle⟩

noncomputable def verticesOf (s : N) : N := vertexDomain hN V Tₙ s
noncomputable def tuplesOf (s : N) : N := finiteSequences hN (verticesOf hz hc I R T C G hG s)

theorem tuplesOf_def (s X : N) :
    Realize EN tupleDomainFormula (extend X (ScottCardinals.pairEnv s Aₙ)) ↔
      X = tuplesOf hz hc I R T C G hG s := by
  rw [seedInner_eq hz hc I R T C G hG]
  exact tupleDomain_unique hN V Rₙ Tₙ s X

theorem mem_verticesOf (typed : IsRelation E T I C) {s : M}
    (hs : InHierarchy EQ A (j s)) (a : N) :
    EN a (verticesOf hz hc I R T C G hG ⟨j s,hs⟩) ↔
      ∃ x, E x (vertexDomain hz I T s) ∧ a.val = v x := by
  change EN a (vertexDomain hN V Tₙ ⟨j s,hs⟩) ↔ _
  rw [mem_vertexDomain hN V Tₙ ⟨j s,hs⟩ a]
  have he : InDomain EQ TQ a.val (j s) ↔ InDomain EN Tₙ a ⟨j s,hs⟩ :=
    inDomain_iff (hierarchyInclusion hQ A) hN hQ Tₙ a ⟨j s,hs⟩
  rw [← he]
  change (EQ a.val VQ ∧ InDomain EQ TQ a.val (j s)) ↔ _
  constructor
  · rintro ⟨ha,hd⟩
    obtain ⟨x,hx,hax⟩ := (mem_vertexSet hz hc I G hG a.val).mp ha
    exact ⟨x,(mem_vertexDomain hz _ _ _ _).mpr
      ⟨hx,(inDomain_copy_iff hz hc I T C G hG typed hx).mp (hax ▸ hd)⟩,hax⟩
  · rintro ⟨x,hx,hax⟩
    obtain ⟨hxI,hd⟩ := (mem_vertexDomain hz _ _ _ _).mp hx
    exact ⟨hax.symm ▸ vertex_mem hz hc I G hG hxI,
      hax.symm ▸ (inDomain_copy_iff hz hc I T C G hG typed hxI).mpr hd⟩

theorem separates_inner (data : GraphData E I R T C) {s t : M}
    (hs : IsFunction E s (omega hz) (omega hz)) (hsi : Increasing E s)
    (ht : IsFunction E t (omega hz) (omega hz)) (hst : Tail E hz s t)
    (hs' : InHierarchy EQ A (j s)) (ht' : InHierarchy EQ A (j t)) :
    Separates EN Rₙ (verticesOf hz hc I R T C G hG ⟨j s,hs'⟩)
      (verticesOf hz hc I R T C G hG ⟨j t,ht'⟩) := by
  obtain ⟨g,f,hg,hC,hR,hT,K⟩ := canonical_graph hz data
  have typed : IsRelation E T I C := hT.symm ▸ graph_relation hz _ _ _ _
  intro a b ha hb
  obtain ⟨y,hy,hay⟩ := (mem_verticesOf hz hc I R T C G hG typed ht' a).mp ha
  obtain ⟨z,hzV,hbz⟩ := (mem_verticesOf hz hc I R T C G hG typed ht' b).mp hb
  have hyI := ((mem_vertexDomain hz _ _ _ _).mp hy).1
  have hzI := ((mem_vertexDomain hz _ _ _ _).mp hzV).1
  have K' : GraphContext hz I (colors hz g) (compatibility hz (colors hz g)) f := hC ▸ K
  have eT : T = colorGraph hz I (colors hz g) := hC ▸ hT
  obtain ⟨x,hx,hxy,hxz⟩ := distinguishes_in_domain hg K' hs hsi ht hst (eT ▸ hy) hzI
  have hxI := ((mem_vertexDomain hz _ _ _ _).mp hx).1
  let c : N := ⟨v x,mem_of_mem hQ (V).property (vertex_mem hz hc I G hG hxI)⟩
  have hx' := (mem_verticesOf hz hc I R T C G hG typed hs' c).mpr ⟨x,eT.symm ▸ hx,rfl⟩
  have edges (d : N) {w : M} (hw : E w I) (ed : d.val = v w) :
      Rel EN Rₙ c d ↔ Rel E R x w := by
    rw [← (hierarchyInclusion hQ A).rel_iff hN hQ]
    change Rel EQ RQ (v x) d.val ↔ _
    rw [ed,copied_edge_iff hz hc I G hG R hxI hw]
  refine ⟨c,hx',(edges a hyI hay).mpr (hR.symm ▸ hxy),?_⟩
  intro hne he
  apply hxz _ (hR ▸ (edges b hzI hbz).mp he)
  intro eq
  exact hne (Subtype.ext (hbz.trans ((congrArg v eq).trans hay.symm)))

theorem exists_inner_injection (data : GraphData E I R T C) {s t : M}
    (hs : IsFunction E s (omega hz) (omega hz)) (hsi : Increasing E s)
    (ht : IsFunction E t (omega hz) (omega hz)) (hst : Tail E hz s t)
    (hs' : InHierarchy EQ A (j s)) (ht' : InHierarchy EQ A (j t)) :
    ∃ p, IsInjection EN p (tuplesOf hz hc I R T C G hG ⟨j t,ht'⟩)
      (power hN (tuplesOf hz hc I R T C G hG ⟨j s,hs'⟩)) :=
  exists_neighborhood_injection hN (separates_inner hz hc I R T C G hG data hs hsi ht hst hs' ht')

end Boffa.InternalCopiedNeighborhoodCode
