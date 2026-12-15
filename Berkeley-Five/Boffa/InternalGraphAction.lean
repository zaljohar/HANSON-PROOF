import Boffa.InternalRowAction
import Boffa.InternalGroundFiniteEvaluation

namespace Boffa.InternalManuscriptAction
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFullNameDecisions InternalChoice InternalRankReservoir InternalGenericRows
  InternalGenericVertices GenericQuotient InternalNoNewSubsets InternalCopiedGraph
  InternalTupleTransport InternalRowTupleRecovery InternalRowEnumeration InternalFiniteSequences
  InternalPackedTermEvaluation

universe u
variable {M N : Type u} {E : M → M → Prop} {D : N → N → Prop}

def asEmbedding (f : MembershipIso E D) : InitialEmbedding E D where
  toFun := f.toEquiv
  injective := f.toEquiv.injective
  mem_iff := f.map_mem
  members := by
    intro x z hz
    obtain ⟨y,rfl⟩ := f.toEquiv.surjective z
    exact ⟨y,(f.map_mem y x).mp hz,rfl⟩

theorem map_relation_eq (f : MembershipIso E D) (hm : ZFModel E) (hn : ZFModel D)
    {a b c : M} {a' b' c' : N} (h : IsRelation E a b c) (h' : IsRelation D a' b' c')
    (forward : ∀ x y, Rel E a x y → Rel D a' (f.toEquiv x) (f.toEquiv y))
    (back : ∀ x y, Rel D a' x y → ∃ u v, Rel E a u v ∧ f.toEquiv u = x ∧ f.toEquiv v = y) :
    f.toEquiv a = a' := by
  apply graph_ext hn ((asEmbedding f).map_relation hm hn h) h'
  intro x y
  constructor
  · obtain ⟨u,rfl⟩ := f.toEquiv.surjective x
    obtain ⟨v,rfl⟩ := f.toEquiv.surjective y
    exact fun hv => forward u v (((asEmbedding f).rel_iff hm hn a u v).mp hv)
  · intro hxy
    obtain ⟨u,v,hv,rfl,rfl⟩ := back x y hxy
    exact ((asEmbedding f).rel_iff hm hn a u v).mpr hv

structure GraphMotion (hZF : ZFModel E) (hAC : Choice E) (I C R B : M) (g : M → M) : Prop where
  maps : ∀ x, E x I → E (g x) I
  onto : ∀ y, E y I → ∃ x, E x I ∧ g x = y
  vertices : ∀ x, E x I → MovesVertex hZF hAC C x (g x)
  edges : ∀ x y, E x I → E y I → (Rel E R (g x) (g y) ↔ Rel E R x y)
  colors : ∀ x b, E x I → (Rel E B (g x) b ↔ Rel E B x b)

variable {hZF : ZFModel E} {hAC : Choice E} {I C F R B L : M} {π : M ≃ M} {g : M → M}
  (l : Lift hZF hAC I C F π) (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
local notation "T" => ForcingSymmetry.transport (Lift.action l) G
local notation "hT" => Lift.generic l G hG
local notation "J" => ForcingSymmetry.quotientEquiv (Lift.action l) G (GroundPoset.Generic.filter hG)
local notation "iso" => ForcingSymmetry.quotientIso (Lift.action l) G (GroundPoset.Generic.filter hG)
local notation "src" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
local notation "dst" => InternalSetNameZF.manuscript_zfModel hZF hAC I T hT
local notation "V" => vertex hZF hAC I G hG
local notation "W" => vertex hZF hAC I T hT
local notation "j" => embedding hZF hAC I G hG
local notation "k" => embedding hZF hAC I T hT

set_option maxHeartbeats 800000 in
theorem map_graph (m : GraphMotion hZF hAC I C R B g) (hb : IsRelation E B I L) :
    J (copiedGraph hZF hAC I G hG R B L) = copiedGraph hZF hAC I T hT R B L := by
  have hv : ∀ x, E x I → J (V x) = W (g x) :=
    fun x hx => map_vertex l G hG (m.vertices x hx)
  have hs : J (vertexSet hZF hAC I G hG) = vertexSet hZF hAC I T hT := by
    apply ZFModel.extensionality dst
    intro z
    obtain ⟨u,rfl⟩ := (J).surjective z
    refine (MembershipIso.map_mem iso u _).trans ?_
    rw [mem_vertexSet,mem_vertexSet]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨g x,m.maps x hx,hv x hx⟩
    · rintro ⟨y,hy,he⟩
      obtain ⟨x,hx,rfl⟩ := m.onto y hy
      exact ⟨x,hx,(J).injective (he.trans (hv x hx).symm)⟩
  have hr : J (copiedEdges hZF hAC I G hG R) = copiedEdges hZF hAC I T hT R := by
    have a := copied_edges_relation hZF hAC I G hG R
    have b := copied_edges_relation hZF hAC I T hT R
    apply map_relation_eq iso src dst a b
    · intro u v h
      obtain ⟨hu,hv'⟩ := rel_typed src a h
      obtain ⟨x,hx,rfl⟩ := (mem_vertexSet hZF hAC I G hG u).mp hu
      obtain ⟨y,hy,rfl⟩ := (mem_vertexSet hZF hAC I G hG v).mp hv'
      change Rel _ _ (J (V x)) (J (V y))
      rw [hv x hx,hv y hy]
      exact
        (copied_edge_iff hZF hAC I T hT R (m.maps x hx) (m.maps y hy)).mpr
          ((m.edges x y hx hy).mpr ((copied_edge_iff hZF hAC I G hG R hx hy).mp h))
    · intro u v h
      obtain ⟨hu,hv'⟩ := rel_typed dst b h
      obtain ⟨x',hx',rfl⟩ := (mem_vertexSet hZF hAC I T hT u).mp hu
      obtain ⟨y',hy',rfl⟩ := (mem_vertexSet hZF hAC I T hT v).mp hv'
      obtain ⟨x,hx,rfl⟩ := m.onto x' hx'
      obtain ⟨y,hy,rfl⟩ := m.onto y' hy'
      exact ⟨V x,V y,(copied_edge_iff hZF hAC I G hG R hx hy).mpr
        ((m.edges x y hx hy).mp ((copied_edge_iff hZF hAC I T hT R hx' hy').mp h)),hv x hx,hv y hy⟩
  have hc : J (copiedColors hZF hAC I G hG B L) = copiedColors hZF hAC I T hT B L := by
    have a := copied_colors_relation hZF hAC I G hG B L
    have b := copied_colors_relation hZF hAC I T hT B L
    apply map_relation_eq iso src dst a b
    · intro u v h
      obtain ⟨x,hx,rfl⟩ := (mem_vertexSet hZF hAC I G hG u).mp (rel_typed src a h).1
      obtain ⟨d,_,rfl⟩ := copied_color_old hZF hAC I G hG B L h
      change Rel _ _ (J (V x)) (J (j d))
      rw [hv x hx,map_old l G hG d]
      exact
        (copied_color_iff hZF hAC I T hT hb (m.maps x hx) d).mpr
          ((m.colors x d hx).mpr ((copied_color_iff hZF hAC I G hG hb hx d).mp h))
    · intro u v h
      obtain ⟨x',hx',rfl⟩ := (mem_vertexSet hZF hAC I T hT u).mp (rel_typed dst b h).1
      obtain ⟨d,_,rfl⟩ := copied_color_old hZF hAC I T hT B L h
      obtain ⟨x,hx,rfl⟩ := m.onto x' hx'
      exact ⟨V x,j d,(copied_color_iff hZF hAC I G hG hb hx d).mpr
        ((m.colors x d hx).mp ((copied_color_iff hZF hAC I T hT hb hx' d).mp h)),hv x hx,map_old l G hG d⟩
  unfold copiedGraph InternalGraphCopy.graphCode
  have ho : ∀ x y, J (orderedPair src x y) = orderedPair dst (J x) (J y) :=
    (asEmbedding iso).map_orderedPair src dst
  rw [ho,ho,hs,hr,hc]

end Boffa.InternalManuscriptAction
