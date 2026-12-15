import Boffa.InternalVertexStage

namespace Boffa.InternalVertexStage

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalDefinabilityHierarchy InternalOmega InternalRelationOperations InternalFormulaCodes

universe u
variable {M : Type u} {E : M → M → Prop}

theorem vertex_injective (hz : ZFModel E) {x n b F k n' b' F' k' : M}
    (h : Vertex E x n b F k) (h' : Vertex E x n' b' F' k') :
    n = n' ∧ b = b' ∧ F = F' ∧ k = k' := by
  have eq := ((vertex_eq hz _ _ _ _ _).mp h).symm.trans ((vertex_eq hz _ _ _ _ _).mp h')
  simpa only [vertex,orderedPair_eq_iff] using eq

def ColorOf (E : M → M → Prop) (x b : M) : Prop := ∃ n F k, Vertex E x n b F k

def colorReadFormula : Formula 2 := (vertexAt 3 2 4 1 0).exists_.exists_.exists_

theorem colorRead_spec (v : Fin 2 → M) :
    Realize E colorReadFormula v ↔ ColorOf E (v 0) (v 1) := by
  simp only [colorReadFormula,realize_exists,realize_vertexAt,ColorOf]
  rfl

def ParentOf (E : M → M → Prop) (x y : M) : Prop :=
  ∃ n b F k, Vertex E y n b F k ∧ E x F

def parentReadFormula : Formula 2 :=
  ((vertexAt 5 3 2 1 0).and (.member 4 1)).exists_.exists_.exists_.exists_

theorem parentRead_spec (v : Fin 2 → M) :
    Realize E parentReadFormula v ↔ ParentOf E (v 0) (v 1) := by
  simp only [parentReadFormula,realize_exists,realize_and,realize_vertexAt,Realize,ParentOf]
  rfl

def adjacencyFormula : Formula 2 :=
  parentReadFormula.or (parentReadFormula.rename (binaryVars 1 0))

noncomputable def colorGraph (hz : ZFModel E) (I C : M) : M :=
  graph hz colorReadFormula Fin.elim0 I C

noncomputable def edgeGraph (hz : ZFModel E) (I : M) : M :=
  graph hz adjacencyFormula Fin.elim0 I I

theorem rel_colorGraph (hz : ZFModel E) (I C x b : M) :
    Rel E (colorGraph hz I C) x b ↔ E x I ∧ E b C ∧ ColorOf E x b := by
  rw [colorGraph,rel_graph hz,colorRead_spec]
  rfl

theorem rel_edgeGraph (hz : ZFModel E) (I x y : M) :
    Rel E (edgeGraph hz I) x y ↔ E x I ∧ E y I ∧ (ParentOf E x y ∨ ParentOf E y x) := by
  rw [edgeGraph,rel_graph hz,adjacencyFormula,realize_or,realize_rename,parentRead_spec,parentRead_spec]
  rfl

variable (hz : ZFModel E) {C H f I : M}
variable (hstage : ∀ i V, Rel E f i V → ∃ P, IsHistoryUnion E i f P ∧ IsStage E V i C P H (omega hz))
variable (hI : ∀ x, E x I ↔ ∃ i V, Rel E f i V ∧ E x V)

include hstage hI
theorem vertex_readout {x : M} (hx : E x I) :
    ∃ i V P b F k, Rel E f i V ∧ IsHistoryUnion E i f P ∧
      E x V ∧ Vertex E x i b F k ∧ E b C ∧ E k (omega hz) ∧
      IsInternallyFinite E F (omega hz) ∧ Parents E F i b P H := by
  obtain ⟨i,V,hiV,hxV⟩ := (hI x).mp hx
  obtain ⟨P,hP,hV⟩ := hstage i V hiV
  obtain ⟨b,F,k,hz',hb,hk,hF,hparents⟩ := (hV x).mp hxV
  exact ⟨i,V,P,b,F,k,hiV,hP,hxV,hz',hb,hk,hF,hparents⟩

include hz in
theorem parent_stage_lt {x y i j c d F G k l : M}
    (hy : E y I) (hx' : Vertex E x i c F k) (hy' : Vertex E y j d G l)
    (hxy : ParentOf E x y) : E i j := by
  obtain ⟨m,V,P,b,S,a,_,hP,_,hy₁,_,_,_,hp⟩ := vertex_readout hz hstage hI hy
  have ⟨hmj,_,_,_⟩ := vertex_injective hz hy₁ hy'
  obtain ⟨m',b',S',a',hy₂,hx⟩ := hxy
  have ⟨_,_,hs,_⟩ := vertex_injective hz hy₂ hy₁
  obtain ⟨k',hk,W,hkW,hxW⟩ := (hP x).mp (hp x (hs ▸ hx)).1
  obtain ⟨_,_,hW⟩ := hstage k' W hkW
  obtain ⟨e,T,v,hx₂,_,_,_,_⟩ := (hW x).mp hxW
  have ⟨he,_,_,_⟩ := vertex_injective hz hx' hx₂
  exact hmj ▸ he.symm ▸ hk

theorem colorGraph_function : IsFunction E (colorGraph hz I C) I C := by
  apply graph_function hz
  · intro x b d _ _ _ hb hd
    obtain ⟨i,F,k,hb'⟩ := (colorRead_spec _).mp hb
    obtain ⟨j,G,l,hd'⟩ := (colorRead_spec _).mp hd
    exact (vertex_injective hz hb' hd').2.1
  · intro x hx
    obtain ⟨i,V,P,b,F,k,_,_,_,hb,hbC,_,_,_⟩ := vertex_readout hz hstage hI hx
    exact ⟨b,hbC,(colorRead_spec _).mpr ⟨i,F,k,hb⟩⟩


open InternalUnboundedFunctions InternalOrdinals

omit hstage hI in
theorem edge_symmetric (I : M) : Symmetric (Rel E (edgeGraph hz I)) := by
  intro x y
  rw [rel_edgeGraph,rel_edgeGraph]
  exact fun ⟨hx,hy,h⟩ => ⟨hy,hx,h.symm⟩

theorem edge_irrefl : ∀ x, ¬ Rel E (edgeGraph hz I) x x := by
  intro x hx
  obtain ⟨hx,_,hp|hp⟩ := (rel_edgeGraph hz I x x).mp hx <;>
    obtain ⟨i,_,_,_,_,_,_,_,_,h,_,_,_,_⟩ := vertex_readout hz hstage hI hx <;>
    exact not_mem_self hz i (parent_stage_lt hz hstage hI hx h h hp)

/-- Every internally finite compatible parent pattern occurs at the specified
stage, provided the named parents are from earlier stages. -/
theorem vertex_pattern (hf : IsFunctionOn E f (omega hz)) {i b F k : M}
    (hi : E i (omega hz)) (hb : E b C) (hk : E k (omega hz))
    (hF : IsInternallyFinite E F (omega hz))
    (hparents : ∀ x, E x F → ∃ j V c G l, E j i ∧ Rel E f j V ∧ E x V ∧
      Vertex E x j c G l ∧ Rel E H b c) :
    E (vertex hz i b F k) I := by
  obtain ⟨V,hV⟩ := hf.2.2 i hi
  obtain ⟨P,hP,hV'⟩ := hstage i V hV
  apply (hI _).mpr
  refine ⟨i,V,hV,(hV' _).mpr ⟨b,F,k,(vertex_eq hz _ _ _ _ _).mpr rfl,hb,hk,hF,?_⟩⟩
  intro x hx
  obtain ⟨j,W,c,G,l,hj,hW,hxW,hx',hc⟩ := hparents x hx
  exact ⟨(hP x).mpr ⟨j,hj,W,hW,hxW⟩,j,c,G,l,hj,hx',hc⟩

end Boffa.InternalVertexStage
