import Boffa.InternalGraphNeighborhoods
import Boffa.LemmaTwo

/-! Finite tuple records determine membership in a supported ground set.
The partial graph assembled from corresponding entries and the fixed
support is an actual ground set. -/
namespace Boffa.InternalFiniteOrbits

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalFiniteSets
  InternalTupleTransport InternalWellOrdering InternalChoice LemmaTwo
  InternalDisplacement InternalFiniteRangeFilter InternalFunctionRestrictions

universe u
variable {M : Type u} {E : M → M → Prop}

def Correspond (E : M → M → Prop) (a b x y : M) : Prop :=
  ∃ i, Rel E a i x ∧ Rel E b i y

def FixedOrCorrespond (E : M → M → Prop) (a b c x y : M) : Prop :=
  Correspond E a b x y ∨ ((∃ i, Rel E c i x) ∧ x = y)

def correspondAt {n} (a b x y : Fin n) : Formula n :=
  ((relAt a.succ 0 x.succ).and (relAt b.succ 0 y.succ)).exists_

theorem realize_correspondAt {n} (a b x y : Fin n) (env : Fin n → M) :
    Realize E (correspondAt a b x y) env ↔ Correspond E (env a) (env b) (env x) (env y) := by
  simp only [correspondAt,realize_exists,realize_and,realize_relAt,Correspond]
  rfl

def fixedOrCorrespondFormula : Formula 5 :=
  (correspondAt 2 3 0 1).or (((ranAt 4 0).and (Formula.equal 0 1)))

theorem realize_fixedOrCorrespond (env : Fin 5 → M) :
    Realize E fixedOrCorrespondFormula env ↔
      FixedOrCorrespond E (env 2) (env 3) (env 4) (env 0) (env 1) := by
  simp only [fixedOrCorrespondFormula,realize_or,realize_and,realize_correspondAt,realize_ranAt,
    Realize,Ran,FixedOrCorrespond]

structure Agreement (E : M → M → Prop) (R T a b c : M) : Prop where
  colors : ∀ x y d, Correspond E a b x y → (Rel E T x d ↔ Rel E T y d)
  equality : ∀ x y z w, Correspond E a b x y → Correspond E a b z w → (x = z ↔ y = w)
  edges : ∀ x y z w, Correspond E a b x y → Correspond E a b z w → (Rel E R x z ↔ Rel E R y w)
  fixedEquality : ∀ x y z, Correspond E a b x y → Ran E c z → (x = z ↔ y = z)
  fixedEdges : ∀ x y z, Correspond E a b x y → Ran E c z → (Rel E R x z ↔ Rel E R y z)

theorem fixed_preserves (E : M → M → Prop) {R T a b c : M}
    (hR : Symmetric (Rel E R)) (H : Agreement E R T a b c) :
    (∀ x y d, FixedOrCorrespond E a b c x y → (Rel E T x d ↔ Rel E T y d)) ∧
    (∀ x y z w, FixedOrCorrespond E a b c x y → FixedOrCorrespond E a b c z w →
      (x = z ↔ y = w) ∧ (Rel E R x z ↔ Rel E R y w)) := by
  refine ⟨?_,?_⟩
  · rintro x y d (h|⟨_,rfl⟩)
    · exact H.colors x y d h
    · rfl
  · rintro x y z w (h|⟨hx,rfl⟩) (h'|⟨hz,rfl⟩)
    · exact ⟨H.equality x y z w h h',H.edges x y z w h h'⟩
    · exact ⟨H.fixedEquality x y z h hz,H.fixedEdges x y z h hz⟩
    · exact ⟨(eq_comm.trans (H.fixedEquality z w x h' hx)).trans eq_comm,
        (⟨fun h => hR h,fun h => hR h⟩ : Rel E R x z ↔ Rel E R z x).trans
          ((H.fixedEdges z w x h' hx).trans (⟨fun h => hR h,fun h => hR h⟩ : Rel E R w x ↔ Rel E R x w))⟩
    · exact ⟨Iff.rfl,Iff.rfl⟩

theorem range_enumerated (hz : ZFModel E) {f D : M} (hf : IsFiniteSequence E f D) :
    Enumerated E (omega hz) (range hz f D) := by
  obtain ⟨n,hn,hf'⟩ := (finiteSequence_iff hz f D).mp hf
  exact ⟨n,f,hn,function_to_range hz hf',isRange_range hz hf'.1.1⟩

theorem match_from_agreement (hz : ZFModel E) {I C a b c n k : M}
    (ha : IsFunction E a n I) (hb : IsFunction E b n I) (hc : IsFunction E c k I)
    (hn : E n (omega hz)) (hk : E k (omega hz))
    (hC : ∀ x d, E x I → ColorOf E x d → E d C)
    (agree : Agreement E (edgeGraph hz I) (colorGraph hz I C) a b c) :
    ∃ p X Y, PartialIso E I p ∧ IsBijection E p X Y ∧
      Enumerated E (omega hz) X ∧ Enumerated E (omega hz) Y ∧
      ∀ x y, Rel E p x y ↔ E x I ∧ E y I ∧ FixedOrCorrespond E a b c x y := by
  let X := binaryUnion hz (range hz a I) (range hz c I)
  let Y := binaryUnion hz (range hz b I) (range hz c I)
  let env : Fin 3 → M := extend a (extend b (extend c Fin.elim0))
  let p := graph hz fixedOrCorrespondFormula env I I
  have memX (x : M) : E x X ↔ Ran E a x ∨ Ran E c x :=
    (mem_binaryUnion hz _ _ _).trans
      (or_congr (isRange_range hz ha.1.1 x) (isRange_range hz hc.1.1 x))
  have memY (x : M) : E x Y ↔ Ran E b x ∨ Ran E c x :=
    (mem_binaryUnion hz _ _ _).trans
      (or_congr (isRange_range hz hb.1.1 x) (isRange_range hz hc.1.1 x))
  have spec (x y : M) : Rel E p x y ↔ E x I ∧ E y I ∧ FixedOrCorrespond E a b c x y := by
    rw [rel_graph hz,realize_fixedOrCorrespond]
    rfl
  obtain ⟨hcolors,hmatches⟩ := fixed_preserves E (edge_symmetric hz I) agree
  have typed : IsRelation E p I I := graph_relation hz _ _ _ _
  have func : IsFunctional E p := by
    intro x y z hy hz'
    exact ((hmatches x y x z ((spec x y).mp hy).2.2 ((spec x z).mp hz').2.2).1).mp rfl
  have inj (x y z : M) (hx : Rel E p x z) (hy : Rel E p y z) : x = y :=
    ((hmatches x z y z ((spec x z).mp hx).2.2 ((spec y z).mp hy).2.2).1).mpr rfl
  have colors (x y d : M) (hxy : Rel E p x y) : ColorOf E x d ↔ ColorOf E y d := by
    obtain ⟨hx,hy,h⟩ := (spec x y).mp hxy
    have hcol := hcolors x y d h
    rw [rel_colorGraph,rel_colorGraph] at hcol
    constructor
    · intro hd
      exact (hcol.mp ⟨hx,hC x d hx hd,hd⟩).2.2
    · intro hd
      exact (hcol.mpr ⟨hy,hC y d hy hd,hd⟩).2.2
  have edges (x y z w : M) (hxy : Rel E p x y) (hzw : Rel E p z w) :
      Adj E x z ↔ Adj E y w := by
    obtain ⟨hx,hy,h⟩ := (spec x y).mp hxy
    obtain ⟨hz',hw,h'⟩ := (spec z w).mp hzw
    have he := (hmatches x y z w h h').2
    rw [rel_edgeGraph,rel_edgeGraph] at he
    exact ⟨fun ha => (he.mp ⟨hx,hz',ha⟩).2.2,fun ha => (he.mpr ⟨hy,hw,ha⟩).2.2⟩
  have typedXY : IsRelation E p X Y := by
    intro z hz'
    obtain ⟨x,hx,y,hy,hpair⟩ := typed z hz'
    refine ⟨x,(memX x).mpr ?_,y,(memY y).mpr ?_,hpair⟩
    · rcases ((spec x y).mp ⟨z,hpair,hz'⟩).2.2 with ⟨i,hi,_⟩|⟨h,_⟩
      · exact Or.inl ⟨i,hi⟩
      · exact Or.inr h
    · rcases ((spec x y).mp ⟨z,hpair,hz'⟩).2.2 with ⟨i,_,hi⟩|⟨h,rfl⟩
      · exact Or.inl ⟨i,hi⟩
      · exact Or.inr h
  have total (x : M) (hx : E x X) : ∃ y, Rel E p x y := by
    rcases (memX x).mp hx with ⟨i,hi⟩|⟨i,hi⟩
    · obtain ⟨hin,hxI⟩ := rel_typed hz ha.1.1 hi
      obtain ⟨y,hy⟩ := hb.2 i hin
      exact ⟨y,(spec x y).mpr ⟨hxI,(rel_typed hz hb.1.1 hy).2,Or.inl ⟨i,hi,hy⟩⟩⟩
    · have hxI := (rel_typed hz hc.1.1 hi).2
      exact ⟨x,(spec x x).mpr ⟨hxI,hxI,Or.inr ⟨⟨i,hi⟩,rfl⟩⟩⟩
  have onto (y : M) (hy : E y Y) : ∃ x, Rel E p x y := by
    rcases (memY y).mp hy with ⟨i,hi⟩|⟨i,hi⟩
    · obtain ⟨hin,hyI⟩ := rel_typed hz hb.1.1 hi
      obtain ⟨x,hx⟩ := ha.2 i hin
      exact ⟨x,(spec x y).mpr ⟨(rel_typed hz ha.1.1 hx).2,hyI,Or.inl ⟨i,hx,hi⟩⟩⟩
    · have hyI := (rel_typed hz hc.1.1 hi).2
      exact ⟨y,(spec y y).mpr ⟨hyI,hyI,Or.inr ⟨⟨i,hi⟩,rfl⟩⟩⟩
  have ea : Enumerated E (omega hz) (range hz a I) :=
    range_enumerated hz ((finiteSequence_iff hz _ _).mpr ⟨n,hn,ha⟩)
  have eb : Enumerated E (omega hz) (range hz b I) :=
    range_enumerated hz ((finiteSequence_iff hz _ _).mpr ⟨n,hn,hb⟩)
  have ec : Enumerated E (omega hz) (range hz c I) :=
    range_enumerated hz ((finiteSequence_iff hz _ _).mpr ⟨k,hk,hc⟩)
  exact ⟨p,X,Y,⟨typed,func,inj,colors,edges⟩,⟨⟨⟨⟨typedXY,func⟩,total⟩,inj⟩,onto⟩,
    enumerated_union hz ea ec,enumerated_union hz eb ec,spec⟩


theorem vertexDomain_colorDomain (hz : ZFModel E) (I T u : M) :
    ColorDomain E I T (vertexDomain hz I T u) := by
  intro x y hx hy hcol
  rw [mem_vertexDomain hz I T u x,mem_vertexDomain hz I T u y]
  have h (s : M) : Indexed E T x s ↔ Indexed E T y s := by
    constructor
    · rintro ⟨c,d,hc,hp⟩
      exact ⟨c,d,(hcol c).mpr hc,hp⟩
    · rintro ⟨c,d,hc,hp⟩
      exact ⟨c,d,(hcol c).mp hc,hp⟩
  exact ⟨fun ⟨_,s,hs,hle⟩ => ⟨hy,s,(h s).mp hs,hle⟩,
    fun ⟨_,s,hs,hle⟩ => ⟨hx,s,(h s).mpr hs,hle⟩⟩

theorem agrees_with_full_support (hz : ZFModel E) {R T U V a b d c n : M}
    (hUV : Subset E U V)
    (hnear : ∀ x z, E x U → Rel E R x z → E z V)
    (ha : IsFunction E a n U) (hb : IsFunction E b n U)
    (hfilter : ∀ x, Ran E d x ↔ Ran E c x ∧ E x V) (h : Agreement E R T a b d) :
    Agreement E R T a b c := by
  classical
  refine ⟨h.colors,h.equality,h.edges,?_,?_⟩
  · intro x y z hxy hz'
    by_cases hzV : E z V
    · exact h.fixedEquality x y z hxy ((hfilter z).mpr ⟨hz',hzV⟩)
    · obtain ⟨i,hx,hy⟩ := hxy
      have hxV := hUV x (rel_typed hz ha.1.1 hx).2
      have hyV := hUV y (rel_typed hz hb.1.1 hy).2
      exact ⟨fun e => False.elim (hzV (e ▸ hxV)),fun e => False.elim (hzV (e ▸ hyV))⟩
  · intro x y z hxy hz'
    by_cases hzV : E z V
    · exact h.fixedEdges x y z hxy ((hfilter z).mpr ⟨hz',hzV⟩)
    · obtain ⟨i,hx,hy⟩ := hxy
      exact ⟨fun h => False.elim (hzV (hnear x z (rel_typed hz ha.1.1 hx).2 h)),
        fun h => False.elim (hzV (hnear y z (rel_typed hz hb.1.1 hy).2 h))⟩

theorem supported_membership_agrees (hz : ZFModel E) (hc : Choice E)
    {I R T C U Y a b c n : M} (data : GraphData E I R T C)
    (hU : Subset E U I) (hcolor : ColorDomain E I T U)
    (ha : IsFunction E a n U) (hb : IsFunction E b n U) (hn : E n (omega hz))
    (hseq : IsFiniteSequence E c I)
    (fixes : ∀ g, Automorphism E I R T g →
      (∀ i x, Rel E c i x → Rel E g x x) → tupleImage hz U g Y = Y)
    (h : Agreement E R T a b c) : E a Y ↔ E b Y := by
  obtain ⟨_,f,_,_,hR,hT,K⟩ := canonical_graph hz data
  obtain ⟨k,hk,hc'⟩ := (finiteSequence_iff hz _ _).mp hseq
  have h₁ := enumerated_mono_codomain ha hU
  have h₂ := enumerated_mono_codomain hb hU
  have col (x d : M) (hx : E x I) (hd : ColorOf E x d) : E d C := by
    obtain ⟨i,_,_,b,F,k,_,_,_,hv,hb,_,_,_⟩ := vertex_readout hz K.readout K.vertices hx
    have e := color_unique hz ⟨i,F,k,hv⟩ hd
    exact e ▸ hb
  obtain ⟨p,X,Z,hp,hpXZ,hX,hZ,hp_spec⟩ :=
    match_from_agreement hz h₁ h₂ hc' hn hk col (hR ▸ hT ▸ h)
  obtain ⟨g,hg,hsub⟩ := graphData_homogeneous hz hc data hp hpXZ hX hZ
  have hg_fix (i x : M) (hx : Rel E c i x) : Rel E g x x := by
    have hxI := (rel_typed hz hc'.1.1 hx).2
    exact rel_of_subset hsub x x ((hp_spec x x).mpr ⟨hxI,hxI,Or.inr ⟨⟨i,hx⟩,rfl⟩⟩)
  have eY := fixes g hg hg_fix
  have hg_pair (i x y : M) (hx : Rel E a i x) (hy : Rel E b i y) :
      Rel E (onDomain hz g U) x y := by
    have hxU := (rel_typed hz ha.1.1 hx).2
    have hyU := (rel_typed hz hb.1.1 hy).2
    exact (onDomain_spec hz g U x y).mpr ⟨hxU,hyU,rel_of_subset hsub x y
      ((hp_spec x y).mpr ⟨hU x hxU,hU y hyU,Or.inl ⟨i,hx,hy⟩⟩)⟩
  have himage : TupleImage E (onDomain hz g U) a b := by
    intro i y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := ha.2 i (rel_typed hz hb.1.1 hy).1
      exact ⟨x,hx,hg_pair i x y hx hy⟩
    · rintro ⟨x,hx,hy⟩
      obtain ⟨z,hz'⟩ := hb.2 i (rel_typed hz ha.1.1 hx).1
      have eq := (onDomain_bijection hz hU hcolor hg).1.1.1.2 x y z hy (hg_pair i x z hx hz')
      exact eq.symm ▸ hz'
  have ha_seq : IsFiniteSequence E a U := (finiteSequence_iff hz _ _).mpr ⟨n,hn,ha⟩
  have hb_seq : IsFiniteSequence E b U := (finiteSequence_iff hz _ _).mpr ⟨n,hn,hb⟩
  have hab := (rel_tupleMap hz (onDomain hz g U) U U a b).mpr ⟨ha_seq,hb_seq,himage⟩
  constructor
  · intro haY
    rw [← eY,tupleImage,mem_range hz b]
    exact ⟨(mem_finiteSequences hz U b).mpr hb_seq,a,(rel_restrict hz _ _ _ _).mpr ⟨hab,haY⟩⟩
  · intro hbY
    have hbY' : E b (tupleImage hz U g Y) := eY.symm ▸ hbY
    rw [tupleImage,mem_range hz b] at hbY'
    obtain ⟨_,a',ha'⟩ := hbY'
    obtain ⟨ha't,ha'Y⟩ := (rel_restrict hz _ _ _ _).mp ha'
    have inj := tupleMap_injection hz (onDomain_bijection hz hU hcolor hg).1
    have eq := inj.2 a' a b ha't hab
    exact eq ▸ ha'Y

end Boffa.InternalFiniteOrbits
