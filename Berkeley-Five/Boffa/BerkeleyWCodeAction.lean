import Boffa.BerkeleyWCodeRules

/-! A graph automorphism acts only on the vertices in a tuple. Its action
preserves all five tables, including those comparing the two tuples. -/
namespace Berkeley.WCode

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalGraphRecords
  InternalFiniteOrbits InternalRankedRecords InternalCumulativeHierarchy
  InternalFiniteSequences InternalTupleTransport InternalFunctionUpdates
  InternalDisplacement InternalSequenceOrder SequenceCompactness

variable {W : Type} {E : W → W → Prop} (hz : ZFModel E)

open LemmaTwo

def Entries (E : W → W → Prop) (I a : W) : Prop :=
  ∀ i x, Rel E a i x → E x I

include hz in
theorem entries {I U a : W} (hU : Subset E U I) (h : IsFiniteSequence E a U) :
    Entries E I a := by
  obtain ⟨_,_,ha⟩ := h
  exact fun _ _ he => hU _ (rel_typed hz ha.1.1 he).2

theorem act_space {I R T U V g x : W} (hU : Subset E U I)
    (hcol : ColorDomain E I T U) (hg : Automorphism E I R T g)
    (hx : E x (space hz V U)) : ∃ x', E x' (space hz V U) ∧ Moves hz g x x' := by
  obtain ⟨B,a,rfl,hB,ha⟩ := (mem_space hz _ _ _).mp hx
  have h := onDomain_bijection hz hU hcol hg
  obtain ⟨a',ha',hm⟩ := exists_image hz h.1.1 ha
  refine ⟨orderedPair hz B a',(pair_mem hz _ _ _ _).mpr ⟨hB,ha'⟩,B,a,a',rfl,rfl,?_⟩
  intro i y
  rw [hm i y]
  apply exists_congr
  intro z
  rw [onDomain_spec]
  apply and_congr_right
  intro hz'
  refine ⟨fun h => h.2.2,fun h' => ?_⟩
  have hzU := entries hz (show Subset E U U from fun _ h => h) ha i z hz'
  have hzI := hU _ hzU
  have hyI := (rel_typed hz hg.1.1.1.1.1 h').2
  have hyU := (hcol z y hzI hyI (fun d => hg.2.2 _ _ d h')).mp hzU
  exact ⟨hzU,hyU,h'⟩

section
variable {I R T g a a' b b' : W} (hg : Automorphism E I R T g)
    (ha : Entries E I a) (ha' : TupleImage E g a a')
    (hb : Entries E I b) (hb' : TupleImage E g b b')

include hg ha ha' in
theorem dom_eq (n : W) : IsDomain E n a ↔ IsDomain E n a' := by
  have h (i : W) : (∃ x, Rel E a i x) ↔ (∃ y, Rel E a' i y) := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := hg.1.1.1.2 x (ha i x hx)
      exact ⟨y,(ha' i y).mpr ⟨x,hx,hy⟩⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,_⟩ := (ha' i y).mp hy
      exact ⟨x,hx⟩
  exact ⟨fun hn i => (hn i).trans (h i),fun hn i => (hn i).trans (h i).symm⟩

include hg ha ha' in
theorem color_eq : ColorSample E T a = ColorSample E T a' := by
  funext i d
  apply propext
  constructor
  · rintro ⟨x,hx,hc⟩
    obtain ⟨y,hy⟩ := hg.1.1.1.2 x (ha i x hx)
    exact ⟨y,(ha' i y).mpr ⟨x,hx,hy⟩,(hg.2.2 _ _ _ hy).mpr hc⟩
  · rintro ⟨y,hy,hc⟩
    obtain ⟨x,hx,h⟩ := (ha' i y).mp hy
    exact ⟨x,hx,(hg.2.2 _ _ _ h).mp hc⟩

include hg ha ha' hb' in
theorem same_eq : EqualitySample E a b = EqualitySample E a' b' := by
  funext i j
  apply propext
  constructor
  · rintro ⟨x,hx,hz'⟩
    obtain ⟨y,hy⟩ := hg.1.1.1.2 x (ha i x hx)
    exact ⟨y,(ha' i y).mpr ⟨x,hx,hy⟩,(hb' j y).mpr ⟨x,hz',hy⟩⟩
  · rintro ⟨y,hy,hz'⟩
    obtain ⟨x,hx,h⟩ := (ha' i y).mp hy
    obtain ⟨z,hz'',h'⟩ := (hb' j y).mp hz'
    exact ⟨x,hx,(hg.1.1.2 z x y h' h) ▸ hz''⟩

include hg ha ha' hb hb' in
theorem edge_eq : EdgeSample E R a b = EdgeSample E R a' b' := by
  funext i j
  apply propext
  constructor
  · rintro ⟨x,z,hx,hz',he⟩
    obtain ⟨y,hy⟩ := hg.1.1.1.2 x (ha i x hx)
    obtain ⟨w,hw⟩ := hg.1.1.1.2 z (hb j z hz')
    exact ⟨y,w,(ha' i y).mpr ⟨x,hx,hy⟩,(hb' j w).mpr ⟨z,hz',hw⟩,(hg.2.1 _ _ _ _ hy hw).mpr he⟩
  · rintro ⟨y,w,hy,hw,he⟩
    obtain ⟨x,hx,h⟩ := (ha' i y).mp hy
    obtain ⟨z,hz',h'⟩ := (hb' j w).mp hw
    exact ⟨x,z,hx,hz',(hg.2.1 _ _ _ _ h h').mp he⟩

include hg ha ha' hb hb' in
theorem record_eq (p : W) : Record hz R T a b p ↔ Record hz R T a' b' p := by
  simp only [Record,Fields,dom_eq hg ha ha',dom_eq hg hb hb',color_eq hg ha ha',
    same_eq hg ha ha' ha',same_eq hg ha ha' hb',edge_eq hg ha ha' ha ha',edge_eq hg ha ha' hb hb']

include hg ha ha' hb hb' in
theorem mark_eq (s H B : W) : Mark hz R T s H b B a ↔ Mark hz R T s H b' B a' := by
  simp only [Mark,dom_eq hg ha ha',dom_eq hg hb hb',color_eq hg ha ha',edge_eq hg ha ha' hb hb']
end

theorem invariant {I R T U V U' V' : W} (s : W)
    (hU : Subset E U I) (hU' : Subset E U' I) :
    let A := space hz V U
    let Z := space hz V' U'
    Invariant hz I R T A Z (encoder hz R T s A Z) ∧
    Invariant hz I R T A Z (decoder hz R T A Z) := by
  dsimp only
  constructor
  · rintro g hg _ _ _ _ hx hx' hy hy' ⟨B,a,a',rfl,rfl,ha'⟩ ⟨H,b,b',rfl,rfl,hb'⟩
    have ha := entries hz hU ((pair_mem hz _ _ _ _).mp hx).2
    have hb := entries hz hU' ((pair_mem hz _ _ _ _).mp hy).2
    rw [rel_encode hz R T s hy hx,rel_encode hz R T s hy' hx',mark_eq hz hg ha ha' hb hb']
  · rintro g hg _ _ _ _ hx hx' hy hy' ⟨B,a,a',rfl,rfl,ha'⟩ ⟨H,b,b',rfl,rfl,hb'⟩
    have ha := entries hz hU ((pair_mem hz _ _ _ _).mp hx).2
    have hb := entries hz hU' ((pair_mem hz _ _ _ _).mp hy).2
    rw [rel_decode hz R T hy hx,rel_decode hz R T hy' hx']
    simp only [Accept,record_eq hz hg ha ha' hb hb']

end Berkeley.WCode
