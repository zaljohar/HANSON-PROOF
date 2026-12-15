import Boffa.BerkeleyWCodeAction
import Boffa.BerkeleyWGraphSeq

/-! Supported subsets of the tagged space. The label consists of actual
ordered pairs of tags and records. Filtering the support keeps only
vertices in the tail domain. -/
namespace Berkeley.WCode

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalGraphRecords
  InternalFiniteOrbits InternalRankedRecords InternalCumulativeHierarchy
  InternalFiniteSequences InternalTupleTransport InternalFunctionUpdates
  InternalDisplacement InternalSequenceOrder SequenceCompactness

variable {W : Type} {E : W → W → Prop} (hz : ZFModel E)

open InternalFiniteSets InternalFiniteRangeFilter InternalFunctionRestrictions

theorem label_exists (Y b R T V : W) :
    ∃ H, Subset E H V ∧ ∀ B p, Rel E H B p ↔ E (orderedPair hz B p) V ∧
      ∃ a, E (orderedPair hz B a) Y ∧ Record hz R T a b p := by
  let φ : Formula 5 := ((orderedPairAt 4 3 2).and ((orderedPairAt 0 3 1).and
    ((Formula.member 0 5).and (recAt 2 1 6 7 8)))).exists_.exists_.exists_.exists_
  let e := extend Y (extend b (params2 R T))
  obtain ⟨H,hH⟩ := hz.separation 4 φ e V
  refine ⟨H,fun z h => ((hH z).mp h).1,?_⟩
  intro B p
  rw [rel_iff_mem_orderedPair hz,hH]
  apply and_congr_right
  intro _
  simp only [φ,realize_exists,realize_and,realize_orderedPairAt,isOrderedPair_iff hz,
    Realize,rec_spec hz]
  change (∃ B' p' a x, orderedPair hz B p = orderedPair hz B' p' ∧
    x = orderedPair hz B' a ∧ E x Y ∧ Record hz R T a b p') ↔ _
  simp only [orderedPair_eq_iff,exists_eq_left]
  exact ⟨fun ⟨_,_,a,_,⟨rfl,rfl⟩,rfl,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨_,_,a,_,⟨rfl,rfl⟩,rfl,h⟩⟩

end Berkeley.WCode

namespace Berkeley.WGraph.Data

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalGraphRecords
  InternalFiniteOrbits InternalRankedRecords InternalCumulativeHierarchy
  InternalFiniteSequences InternalTupleTransport InternalFunctionUpdates
  InternalDisplacement InternalSequenceOrder SequenceCompactness

variable {W : Type} {E : W → W → Prop} {hz : ZFModel E}

open WCode InternalFiniteSets InternalFiniteRangeFilter InternalFunctionRestrictions

variable {δ S θ D I C f : W} (G : Data hz δ S θ D I C f)
local notation "R" => edgeGraph hz I
local notation "T" => colorGraph hz I C
local notation "U" s => vertexDomain hz I (colorGraph hz I C) s
include G

theorem move_of_agreement {a a' c n s : W}
    (ha : IsFunction E a n (U s)) (ha' : IsFunction E a' n (U s))
    (hn : E n (omega hz)) (hc : IsFiniteSequence E c I)
    (hh : Agreement E R T a a' c) :
    ∃ g, Automorphism E I R T g ∧ (∀ i x, Rel E c i x → Rel E g x x) ∧ TupleImage E g a a' := by
  have hU : Subset E (U s) I := fun x hx => ((mem_vertexDomain hz _ _ _ _).mp hx).1
  have h₁ := enumerated_mono_codomain ha hU
  have h₂ := enumerated_mono_codomain ha' hU
  obtain ⟨k,hk,hc⟩ := (finiteSequence_iff hz _ _).mp hc
  have col (x d : W) (hx : E x I) (hd : ColorOf E x d) : E d C := by
    obtain ⟨i,_,_,b,F,k,_,_,_,hv,hb,_,_,_⟩ := vertex_readout hz G.K.readout G.K.vertices hx
    exact (color_unique hz ⟨i,F,k,hv⟩ hd) ▸ hb
  obtain ⟨p,X,Z,hp,hpXZ,hX,hZ,hp_spec⟩ := match_from_agreement hz h₁ h₂ hc hn hk col hh
  obtain ⟨g,hg,hsub⟩ := G.homogeneous hp hpXZ hX hZ
  refine ⟨g,hg,?_,?_⟩
  · intro i x hx
    have hxI := (rel_typed hz hc.1.1 hx).2
    exact rel_of_subset hsub x x ((hp_spec x x).mpr ⟨hxI,hxI,Or.inr ⟨⟨i,hx⟩,rfl⟩⟩)
  · have pair (i x y : W) (hx : Rel E a i x) (hy : Rel E a' i y) : Rel E g x y :=
      rel_of_subset hsub x y ((hp_spec x y).mpr
        ⟨(rel_typed hz h₁.1.1 hx).2,(rel_typed hz h₂.1.1 hy).2,Or.inl ⟨i,hx,hy⟩⟩)
    intro i y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := h₁.2 i (rel_typed hz h₂.1.1 hy).1
      exact ⟨x,hx,pair i x y hx hy⟩
    · rintro ⟨x,hx,hy⟩
      obtain ⟨z,hz'⟩ := h₂.2 i (rel_typed hz h₁.1.1 hx).1
      exact (hg.1.1.1.1.2 x z y (pair i x z hx hz') hy) ▸ hz'

theorem covers {s t V V' γ : W}
    (hs : E s S) (ht : E t S) (hst : Tail E hz s t)
    (hl : IsLevel E γ V') (hγ : InternalDefinabilityHierarchy.IsLimit E γ)
    (hω : E (omega hz) γ) (htags : ∀ B, Subset E B V → E B V')
    (hbound : ∀ x d, E x (U s) → Rel E T x d → E d V')
    (Y c : W) (hY : Subset E Y (space hz V (U s))) (hc : IsFiniteSequence E c I)
    (hfix : ∀ g, Automorphism E I R T g → (∀ i x, Rel E c i x → Rel E g x x) →
      ∀ x x', E x Y → E x' (space hz V (U s)) → Moves hz g x x' → E x' Y) :
    ∃ y, E y (space hz V' (U t)) ∧ ∀ x, E x (space hz V (U s)) →
      (E x Y ↔ Rel E (decoder hz R T (space hz V (U s)) (space hz V' (U t))) y x) := by
  have hU : Subset E (U s) I := fun x hx => ((mem_vertexDomain hz _ _ _ _).mp hx).1
  have hT := colorGraph_function hz G.K.readout G.K.vertices
  obtain ⟨b,hb,hfilter⟩ := exists_range_filter hz (U t) hc
  obtain ⟨H,hH,spec⟩ := label_exists hz Y b R T V'
  have hy := (pair_mem hz V' (U t) H b).mpr ⟨hH,hb⟩
  refine ⟨_,hy,?_⟩
  obtain ⟨m,hm,hb⟩ := (finiteSequence_iff hz _ _).mp hb
  intro x hx
  obtain ⟨B,a,rfl,hB,ha⟩ := (mem_space hz _ _ _).mp hx
  obtain ⟨n,hn,ha⟩ := (finiteSequence_iff hz _ _).mp ha
  rw [rel_decode hz _ _ hy hx]
  constructor
  · intro h
    obtain ⟨p,hp,hr⟩ := exists_ranked_record hz hl hγ hω ha hb hn hm
      (fun x hx => hT.2 x (hU _ hx)) hbound hT.1.2
    exact ⟨p,(spec B p).mpr ⟨orderedPair_mem hz hl hγ (htags _ hB) hp,a,h,hr⟩,hr⟩
  · rintro ⟨p,hp,hr⟩
    obtain ⟨_,a',ha'Y,hr'⟩ := (spec B p).mp hp
    obtain ⟨k,hk,ha'⟩ := (finiteSequence_iff hz _ _).mp
      ((pair_mem hz _ _ _ _).mp (hY _ ha'Y)).2
    obtain ⟨rfl,hag⟩ := agreement_of_record hz ha' ha hb.1.2 hr' hr
    have hfull := agrees_with_full_support hz (G.domain_subset_tail hs ht hst)
      (fun _ _ h h' => G.in_tail_of_neighbor hs ht hst h h') ha' ha hfilter hag
    obtain ⟨g,hg,hgc,hga⟩ := G.move_of_agreement ha' ha hk hc hfull
    exact hfix g hg hgc _ _ ha'Y hx ⟨B,a',a,rfl,rfl,hga⟩

end Berkeley.WGraph.Data
