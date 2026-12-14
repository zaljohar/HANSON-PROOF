import Boffa.InternalUniformGraph
import Boffa.InternalFiniteSets

/-! Partial color-preserving isomorphisms coded by sets of the ground model.
The finite exception sets need only have a ground finite enumeration. -/
namespace Boffa.InternalStageMatching

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalWellOrdering InternalSetNames
  InternalOmega InternalOrdinals InternalUnboundedFunctions InternalDefinabilityHierarchy
  InternalVertexStage InternalChoice InternalFiniteSets

universe u
variable {M : Type u} {E : M → M → Prop}

def Adj (E : M → M → Prop) (x y : M) : Prop := ParentOf E x y ∨ ParentOf E y x

theorem adj_symm {x y : M} : Adj E x y ↔ Adj E y x := or_comm

def StageOf (E : M → M → Prop) (x n : M) : Prop := ∃ b F k, Vertex E x n b F k

def Below (E : M → M → Prop) (x n : M) : Prop := ∃ i, E i n ∧ StageOf E x i

def Dom (E : M → M → Prop) (p x : M) : Prop := ∃ y, Rel E p x y
def Ran (E : M → M → Prop) (p y : M) : Prop := ∃ x, Rel E p x y

def stageOfAt {n} (x i : Fin n) : Formula n :=
  (vertexAt x.succ.succ.succ i.succ.succ.succ 2 1 0).exists_.exists_.exists_

theorem realize_stageOfAt {n} (x i : Fin n) (a : Fin n → M) :
    Realize E (stageOfAt x i) a ↔ StageOf E (a x) (a i) := by
  simp only [stageOfAt,realize_exists,realize_vertexAt,StageOf]
  rfl

def belowAt {n} (x i : Fin n) : Formula n :=
  ((Formula.member 0 i.succ).and (stageOfAt x.succ 0)).exists_

theorem realize_belowAt {n} (x i : Fin n) (a : Fin n → M) :
    Realize E (belowAt x i) a ↔ Below E (a x) (a i) := by
  simp only [belowAt,realize_exists,realize_and,Realize,realize_stageOfAt,Below]
  rfl

def adjAt {n} (x y : Fin n) : Formula n := adjacencyFormula.rename (binaryVars x y)

theorem realize_adjAt {n} (x y : Fin n) (a : Fin n → M) :
    Realize E (adjAt x y) a ↔ Adj E (a x) (a y) := by
  simp only [adjAt,adjacencyFormula,realize_rename,realize_or,parentRead_spec,Adj]
  rfl

def colorAt {n} (x b : Fin n) : Formula n := colorReadFormula.rename (binaryVars x b)

theorem realize_colorAt {n} (x b : Fin n) (a : Fin n → M) :
    Realize E (colorAt x b) a ↔ ColorOf E (a x) (a b) := by
  simp only [colorAt,realize_rename,colorRead_spec]
  rfl

def parentAt {n} (x y : Fin n) : Formula n := parentReadFormula.rename (binaryVars x y)

theorem realize_parentAt {n} (x y : Fin n) (a : Fin n → M) :
    Realize E (parentAt x y) a ↔ ParentOf E (a x) (a y) := by
  simp only [parentAt,realize_rename,parentRead_spec]
  rfl

def domAt {n} (p x : Fin n) : Formula n := (relAt p.succ x.succ 0).exists_
def ranAt {n} (p y : Fin n) : Formula n := (relAt p.succ 0 y.succ).exists_

theorem realize_domAt {n} (p x : Fin n) (a : Fin n → M) :
    Realize E (domAt p x) a ↔ Dom E (a p) (a x) := by
  simp only [domAt,realize_exists,realize_relAt,Dom]
  rfl

theorem realize_ranAt {n} (p y : Fin n) (a : Fin n → M) :
    Realize E (ranAt p y) a ↔ Ran E (a p) (a y) := by
  simp only [ranAt,realize_exists,realize_relAt,Ran]
  rfl

structure GraphContext (hz : ZFModel E) (I C H f : M) : Prop where
  stages : IsFunctionOn E f (omega hz)
  readout : ∀ i V, Rel E f i V → ∃ P, IsHistoryUnion E i f P ∧
    IsStage E V i C P H (omega hz)
  vertices : StagesUnion E f I
  symm : Symmetric (Rel E H)

variable {hz : ZFModel E} {I C H f : M}

theorem stage_unique (hz : ZFModel E) {x i j : M}
    (hi : StageOf E x i) (hj : StageOf E x j) : i = j := by
  obtain ⟨_,_,_,hi⟩ := hi
  obtain ⟨_,_,_,hj⟩ := hj
  exact (vertex_injective hz hi hj).1

theorem color_unique (hz : ZFModel E) {x b c : M}
    (hb : ColorOf E x b) (hc : ColorOf E x c) : b = c := by
  obtain ⟨_,_,_,hb⟩ := hb
  obtain ⟨_,_,_,hc⟩ := hc
  exact (vertex_injective hz hb hc).2.1

theorem below_iff (hz : ZFModel E) {x i n : M}
    (hx : StageOf E x i) : Below E x n ↔ E i n := by
  constructor
  · rintro ⟨j,hj,hx'⟩
    exact (stage_unique hz hx' hx) ▸ hj
  · exact fun h => ⟨i,h,hx⟩

theorem parent_lt (K : GraphContext hz I C H f) {x y i j : M}
    (hy : E y I) (hx : StageOf E x i) (hy' : StageOf E y j) (h : ParentOf E x y) :
    E i j := by
  obtain ⟨_,_,_,hx⟩ := hx
  obtain ⟨_,_,_,hy'⟩ := hy'
  exact parent_stage_lt hz K.readout K.vertices hy hx hy' h

theorem adj_earlier (K : GraphContext hz I C H f) {x y i j : M}
    (hx : E x I) (hsx : StageOf E x i) (hsy : StageOf E y j)
    (hi : IsOrdinal E i) (hh : E i j) :
    Adj E x y ↔ ParentOf E x y := by
  constructor
  · rintro (h|h)
    · exact h
    · have hj := parent_lt K hx hsy hsx h
      exact (not_mem_self hz i (hi.1 _ hj _ hh)).elim
  · exact Or.inl

theorem not_adj_same (K : GraphContext hz I C H f) {x y n : M}
    (hx : E x I) (hy : E y I) (hsx : StageOf E x n) (hsy : StageOf E y n) :
    ¬ Adj E x y := by
  rintro (h|h)
  · exact not_mem_self hz _ (parent_lt K hy hsx hsy h)
  · exact not_mem_self hz _ (parent_lt K hx hsy hsx h)

theorem stage_in_omega (K : GraphContext hz I C H f) {x n : M}
    (hx : E x I) (hn : StageOf E x n) : E n (omega hz) := by
  obtain ⟨i,_,_,b,F,k,hfi,_,_,hv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hx
  exact (stage_unique hz ⟨b,F,k,hv⟩ hn) ▸ functionOn_typed hz K.stages hfi

theorem compatible_of_parent (K : GraphContext hz I C H f) {x y b c : M}
    (hy : E y I) (hb : ColorOf E y b) (hc : ColorOf E x c) (hp : ParentOf E x y) :
    Rel E H b c := by
  obtain ⟨_,_,_,d,_,_,_,_,_,hv,_,_,_,hpar⟩ := vertex_readout hz K.readout K.vertices hy
  obtain ⟨_,_,F,_,hy',hxF⟩ := hp
  have ⟨_,_,e,_⟩ := vertex_injective hz hy' hv
  obtain ⟨_,j,c',G,k,_,hv',h⟩ := hpar x (e ▸ hxF)
  have ed := color_unique hz ⟨_,_,_,hv⟩ hb
  have ec := color_unique hz ⟨j,G,k,hv'⟩ hc
  exact ed ▸ ec ▸ h

theorem compatible_of_adj (K : GraphContext hz I C H f) {x y b c : M}
    (hx : E x I) (hy : E y I) (hb : ColorOf E x b) (hc : ColorOf E y c)
    (h : Adj E x y) : Rel E H b c := by
  rcases h with h|h
  · exact K.symm (compatible_of_parent K hy hc hb h)
  · exact compatible_of_parent K hx hb hc h

structure PartialIso (E : M → M → Prop) (I p : M) : Prop where
  typed : IsRelation E p I I
  functional : IsFunctional E p
  injective : ∀ x y z, Rel E p x z → Rel E p y z → x = y
  colors : ∀ x y b, Rel E p x y → (ColorOf E x b ↔ ColorOf E y b)
  edges : ∀ x y u v, Rel E p x y → Rel E p u v → (Adj E x u ↔ Adj E y v)

structure BoundedMatch (E : M → M → Prop) (I A B p m : M) : Prop
    extends PartialIso E I p where
  bounds : ∀ x y, Rel E p x y → Below E x m ∧ Below E y m
  source_initial : ∀ x, E x A → Dom E p x
  target_initial : ∀ y, E y B → Ran E p y
  source_closed : ∀ x y, Rel E p x y → ¬ E x A → ∀ z, ParentOf E z x → Dom E p z
  target_closed : ∀ x y, Rel E p x y → ¬ E y B → ∀ z, ParentOf E z y → Ran E p z

theorem inverse_rel (hz : ZFModel E) {I p : M} (hp : IsRelation E p I I) (x y : M) :
    Rel E (inverse hz p I I) x y ↔ Rel E p y x :=
  rel_inverse hz hp x y

theorem inverse_match (hz : ZFModel E) {I A B p m : M}
    (hp : BoundedMatch E I A B p m) : BoundedMatch E I B A (inverse hz p I I) m := by
  have h (x y) := inverse_rel hz hp.typed x y
  refine ⟨⟨graph_relation hz _ _ _ _,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · exact fun x y z hy hz' => hp.injective y z x ((h x y).mp hy) ((h x z).mp hz')
  · exact fun x y z hx hy => hp.functional z x y ((h x z).mp hx) ((h y z).mp hy)
  · exact fun x y b hr => (hp.colors y x b ((h x y).mp hr)).symm
  · exact fun x y u v hxy huv => (hp.edges y x v u ((h x y).mp hxy) ((h u v).mp huv)).symm
  · exact fun x y hr => (hp.bounds y x ((h x y).mp hr)).symm
  · intro x hx
    obtain ⟨y,hy⟩ := hp.target_initial x hx
    exact ⟨y,(h x y).mpr hy⟩
  · intro x hx
    obtain ⟨y,hy⟩ := hp.source_initial x hx
    exact ⟨y,(h y x).mpr hy⟩
  · intro x y hxy hx z hz'
    obtain ⟨u,hu⟩ := hp.target_closed y x ((h x y).mp hxy) hx z hz'
    exact ⟨u,(h z u).mpr hu⟩
  · intro x y hxy hy z hz'
    obtain ⟨u,hu⟩ := hp.source_closed y x ((h x y).mp hxy) hy z hz'
    exact ⟨u,(h u z).mpr hu⟩

end Boffa.InternalStageMatching
