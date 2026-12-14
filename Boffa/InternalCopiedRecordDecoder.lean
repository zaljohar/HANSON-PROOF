import Boffa.InternalGraphDecoder
import Boffa.InternalHierarchyTuples
import Boffa.InternalCopiedNeighborhoodCode
import Boffa.LemmaTwo

namespace Boffa.InternalCopiedRecordDecoder

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalVertexStage InternalGraphNeighborhoods InternalFiniteOrbits InternalGraphRecords
  InternalTupleDomains InternalSequenceOrder InternalConstructibleClass InternalHierarchyZF
  InternalCopiedGraph InternalGenericVertices InternalCopiedTuples InternalTupleTransport
  InternalChoice InternalFullNameDecisions InternalNoNewSubsets GenericQuotient SequenceCompactness
  InternalCopiedNeighborhoodCode InternalHierarchyTuples InternalSupportedRecords InternalGraphDecoder
  InternalSequenceCons InternalRankReservoir InternalWellOrdering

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
local notation "incl" => hierarchyInclusion hQ A
local notation "Rₙ" => edgesInner hz hc I R T C G hG
local notation "Tₙ" => colorsInner hz hc I R T C G hG
local notation "Rₑ" => copiedEdges hz hc I G hG R
local notation "Tₑ" => copiedColors hz hc I G hG T C

theorem vertices_eq (typed : IsRelation E T I C) {s : M} (hs : InHierarchy EQ A (j s)) :
    (verticesOf hz hc I R T C G hG ⟨j s,hs⟩).val =
      subvertexSet hz hc I G hG (vertexDomain hz I T s) := by
  let V := verticesOf hz hc I R T C G hG ⟨j s,hs⟩
  let U := vertexDomain hz I T s
  have hU : Subset E U I := fun x hx => ((mem_vertexDomain hz _ _ _ _).mp hx).1
  apply (hQ).extensionality
  intro a
  rw [mem_subvertexSet hz hc I G hG hU a]
  constructor
  · intro ha
    exact (mem_verticesOf hz hc I R T C G hG typed hs (⟨a,mem_of_mem hQ V.property ha⟩ : N)).mp ha
  · rintro ⟨x,hx,rfl⟩
    let a : N := ⟨v x,mem_of_mem hQ (vertexSetInner hz hc I R T C G hG).property
      (vertex_mem hz hc I G hG (hU x hx))⟩
    exact (mem_verticesOf hz hc I R T C G hG typed hs a).mpr ⟨x,hx,rfl⟩

theorem tuple_set_eq (typed : IsRelation E T I C) {s : M} (hs : InHierarchy EQ A (j s)) :
    (tuplesOf hz hc I R T C G hG ⟨j s,hs⟩).val =
      copiedTupleSet hz hc I G hG (vertexDomain hz I T s) := by
  unfold tuplesOf copiedTupleSet
  rw [tuples_eq hQ,vertices_eq hz hc I R T C G hG typed hs]

theorem transport_of_tupleCopy {U a : M} {a' : Q} (hU : Subset E U I)
    (ha : Rel EQ (tupleCopy hz hc I G hG U) (j a) a') :
    TupleTransport j v a a' := by
  have h := ((rel_tupleCopy hz hc I G hG U (j a) a').mp ha).2.2
  intro i y
  rw [h i y]
  constructor
  · rintro ⟨z,hiz,hzy⟩
    obtain ⟨x,_,rfl,rfl⟩ := (rel_subcopyFunction hz hc I G hG hU z y).mp hzy
    obtain ⟨k,x',rfl,e,hkx⟩ := (j).rel_components_preimage hz hQ hiz
    have eq := (j).injective e
    exact ⟨k,x,rfl,rfl,eq.symm ▸ hkx⟩
  · rintro ⟨k,x,rfl,rfl,hkx⟩
    have ht := ((rel_tupleCopy hz hc I G hG U (j a) a').mp ha).1
    obtain ⟨n,_,hf⟩ := ((j).finiteSequence_iff hz hQ a U).mp ht
    have hx := (rel_typed hz hf.1.1 hkx).2
    exact ⟨j x,((j).rel_iff hz hQ a k x).mpr hkx,
      (rel_subcopyFunction hz hc I G hG hU _ _).mpr ⟨x,hx,rfl,rfl⟩⟩

theorem copy_record (typed : IsRelation E T I C)
    {U V a b p : M} {a' b' : N}
    (hU : Subset E U I) (hV : Subset E V I)
    (ha : Rel EQ (tupleCopy hz hc I G hG U) (j a) a'.val)
    (hb : Rel EQ (tupleCopy hz hc I G hG V) (j b) b'.val)
    (hp : InHierarchy EQ A (j p)) (h : Record hz R T a b p) :
    Record hN Rₙ Tₙ a' b' ⟨j p,hp⟩ := by
  have reads {W s : M} {s' : Q} (hW : Subset E W I)
      (hs : Rel EQ (tupleCopy hz hc I G hG W) (j s) s') :
      ∀ i x, Rel E s i x → E x I := by
    obtain ⟨n,_,hf⟩ := ((j).finiteSequence_iff hz hQ s W).mp
      ((rel_tupleCopy hz hc I G hG W (j s) s').mp hs).1
    exact fun i x hix => hW x (rel_typed hz hf.1.1 hix).2
  apply record_reflected incl hN hQ
  change Record hQ Rₑ Tₑ a'.val b'.val (j p)
  apply record_mapped j hz hQ v (transport_of_tupleCopy hz hc I G hG hU ha)
    (transport_of_tupleCopy hz hc I G hG hV hb) (reads hU ha) (reads hV hb) ?_ ?_ ?_ h
  · exact fun x y hx hy => (vertex_eq_iff hz hc G hG hx hy).mp
  · intro x d hx
    constructor
    · intro hd
      obtain ⟨c,_,rfl⟩ := copied_color_old hz hc I G hG T C hd
      exact ⟨c,rfl,(copied_color_iff hz hc I G hG typed hx c).mp hd⟩
    · rintro ⟨c,rfl,hc'⟩
      exact (copied_color_iff hz hc I G hG typed hx c).mpr hc'
  · exact fun x y hx hy => copied_edge_iff hz hc I G hG R hx hy

theorem exists_inner_surjection [Countable M] (data : GraphData E I R T C)
    (hI : Subset E I (reservoir hz)) (hT : IsFunction E T I C) {s t : M}
    (hs : IsFunction E s (omega hz) (omega hz)) (hsi : Increasing E s)
    (ht : IsFunction E t (omega hz) (omega hz)) (hst : InternalSequenceOrder.Tail E hz s t)
    (hs' : InHierarchy EQ A (j s)) (ht' : InHierarchy EQ A (j t)) :
    let X := tuplesOf hz hc I R T C G hG ⟨j s,hs'⟩
    let Y := tuplesOf hz hc I R T C G hG ⟨j t,ht'⟩
    ∃ p, IsFunction EN p Y (power hN X) ∧
      ∀ Z, EN Z (power hN X) → ∃ y, Rel EN p y Z := by
  let U := vertexDomain hz I T s
  let V := vertexDomain hz I T t
  let Uₙ := verticesOf hz hc I R T C G hG ⟨j s,hs'⟩
  let Vₙ := verticesOf hz hc I R T C G hG ⟨j t,ht'⟩
  let X := tuplesOf hz hc I R T C G hG ⟨j s,hs'⟩
  let Y := tuplesOf hz hc I R T C G hG ⟨j t,ht'⟩
  let tₙ : N := ⟨j t,ht'⟩
  have hUI : Subset E U I := fun x hx => ((mem_vertexDomain hz I T s x).mp hx).1
  have hVI : Subset E V I := fun x hx => ((mem_vertexDomain hz I T t x).mp hx).1
  have hX := tuple_set_eq hz hc I R T C G hG hT.1.1 hs'
  have hY := tuple_set_eq hz hc I R T C G hG hT.1.1 ht'
  have colored : IsFunctional EN Tₙ := by
    intro x y z hy hz'
    apply (incl).injective
    exact (copied_colors_function hz hc I G hG hT).1.2 _ _ _
      (((incl).rel_iff hN hQ _ _ _).mpr hy) (((incl).rel_iff hN hQ _ _ _).mpr hz')
  obtain ⟨p,hp,hdec⟩ := exists_decoder hN Rₙ Tₙ tₙ Vₙ X Y
  refine ⟨p,hp,?_⟩
  intro Z hZ
  have hZsub := (mem_power hN Z X).mp hZ
  obtain ⟨D,c,hD,hpull,hseq,hfix⟩ := LemmaTwo.ground_pullback_finite_support hz hc I G hG
    hT.1.1 hUI (fun x hx => hI x (hUI x hx)) (vertexDomain_colorDomain hz I T s) Z.property
  obtain ⟨b,H,z,hb,hzV,hzT,hcode⟩ := supported_codes hz hc data hs hsi ht hst hD hseq hfix
  obtain ⟨q,hq,_⟩ := exists_unique_copied_tuple hz hc I G hG hVI hb
  have hqY : EQ q Y.val := hY.symm ▸
    (rel_typed hQ (tupleCopy_bijection hz hc I G hG hVI).1.1.1.1 hq).2
  let bₙ : N := ⟨q,mem_of_mem hQ Y.property hqY⟩
  have hbₙ : IsFiniteSequence EN bₙ Vₙ := (mem_finiteSequences hN Vₙ bₙ).mp hqY
  let zₙ : N := ⟨v z,mem_of_mem hQ (vertexSetInner hz hc I R T C G hG).property
    (vertex_mem hz hc I G hG (hVI z hzV))⟩
  have hzₙ : EN zₙ Vₙ := (mem_verticesOf hz hc I R T C G hG hT.1.1 ht' zₙ).mpr ⟨z,hzV,rfl⟩
  have hlabel := (copied_color_iff hz hc I G hG hT.1.1 (hVI z hzV) _).mpr hzT
  have hlabel' : IsOrderedPair EQ (j (orderedPair hz t H)) (j t) (j H) :=
    ((j).orderedPair_iff hz hQ _ _ _).mpr ((isOrderedPair_iff hz _ _ _).mpr rfl)
  have hHₙ := (pair_components hQ (rel_components hQ (Tₙ).property hlabel).2 hlabel').2
  let Hₙ : N := ⟨j H,hHₙ⟩
  have hcolₙ : Rel EN Tₙ zₙ (orderedPair hN tₙ Hₙ) := by
    apply ((incl).rel_iff hN hQ _ _ _).mp
    rw [(incl).map_orderedPair hN hQ]
    have eq := (j).map_orderedPair hz hQ t H
    exact eq ▸ hlabel
  let y := prepend hN hbₙ hzₙ
  have hy := cons_prepend hN hbₙ hzₙ
  have hyY : EN y Y := (mem_finiteSequences hN _ _).mpr (cons_finiteSequence hN hbₙ hzₙ hy)
  refine ⟨y,(hdec y Z).mpr ⟨hyY,?_⟩⟩
  intro a
  by_cases ha : EN a X
  · have haAmbient : EQ a.val (copiedTupleSet hz hc I G hG U) := hX ▸ ha
    have bij := tupleCopy_bijection hz hc I G hG hUI
    obtain ⟨w,hax⟩ := bij.2 a.val haAmbient
    obtain ⟨x,hxₘ,rfl⟩ := (j).members (finiteSequences hz U) w
      (rel_typed hQ bij.1.1.1.1 hax).1
    have hx := (mem_finiteSequences hz U x).mp hxₘ
    have pull := hpull x hx a.val hax
    have decode := (hcode x hx).2
    have hcopy {r : M} (hr : E r H) (rec : Record hz R T x b r) :
        ∃ rₙ : N, EN rₙ Hₙ ∧ Record hN Rₙ Tₙ a bₙ rₙ := by
      have hjr := (j).mem_iff r H |>.mpr hr
      let rₙ : N := ⟨j r,mem_of_mem hQ Hₙ.property hjr⟩
      exact ⟨rₙ,hjr,copy_record hz hc I R T C G hG hT.1.1 hUI hVI (a' := a) (b' := bₙ) hax hq rₙ.property rec⟩
    constructor
    · intro haZ
      obtain ⟨r,hr,hrec⟩ := decode.mp (pull.mpr haZ)
      exact ⟨ha,(reads_at_cons hN colored hbₙ hy hcolₙ).mpr (hcopy hr hrec)⟩
    · rintro ⟨_,haReads⟩
      obtain ⟨rₙ,hrₙ,hrecₙ⟩ := (reads_at_cons hN colored hbₙ hy hcolₙ).mp haReads
      obtain ⟨r,hr,er⟩ := (j).members H rₙ.val hrₙ
      obtain ⟨q₀,hq₀⟩ := (hcode x hx).1
      have recQ := record_mapped j hz hQ v (transport_of_tupleCopy hz hc I G hG hUI hax)
        (transport_of_tupleCopy hz hc I G hG hVI hq)
        (by
          obtain ⟨n,_,hf⟩ := hx
          exact fun i x hx => hUI x (rel_typed hz hf.1.1 hx).2)
        (by
          obtain ⟨n,_,hf⟩ := hb
          exact fun i x hx => hVI x (rel_typed hz hf.1.1 hx).2)
        (fun x y hx hy => (vertex_eq_iff hz hc G hG hx hy).mp)
        (by
          intro x d hx
          constructor
          · intro hd
            obtain ⟨c,_,rfl⟩ := copied_color_old hz hc I G hG T C hd
            exact ⟨c,rfl,(copied_color_iff hz hc I G hG hT.1.1 hx c).mp hd⟩
          · rintro ⟨c,rfl,hc'⟩
            exact (copied_color_iff hz hc I G hG hT.1.1 hx c).mpr hc')
        (fun x y hx hy => copied_edge_iff hz hc I G hG R hx hy) hq₀
      have eQ : j q₀ = j r := by
        have jrec := record_mapped (incl) hN hQ (incl)
          (fun i y => by
            constructor
            · intro h
              obtain ⟨k,x,ek,ex,hkx⟩ := (incl).rel_components_preimage hN hQ h
              exact ⟨k,x,ek,ex,hkx⟩
            · rintro ⟨k,x,rfl,rfl,hkx⟩
              exact ((incl).rel_iff hN hQ _ _ _).mpr hkx)
          (fun i y => by
            constructor
            · intro h
              obtain ⟨k,x,ek,ex,hkx⟩ := (incl).rel_components_preimage hN hQ h
              exact ⟨k,x,ek,ex,hkx⟩
            · rintro ⟨k,x,rfl,rfl,hkx⟩
              exact ((incl).rel_iff hN hQ _ _ _).mpr hkx)
          (I := vertexSetInner hz hc I R T C G hG)
          (fun i x hx => by
            obtain ⟨_,_,hf⟩ := (mem_finiteSequences hN Uₙ a).mp ha
            obtain ⟨x',hx',e⟩ := (mem_verticesOf hz hc I R T C G hG hT.1.1 hs' x).mp
              (rel_typed hN hf.1.1 hx).2
            change EQ x.val (vertexSet hz hc I G hG)
            exact e.symm ▸ vertex_mem hz hc I G hG (hUI x' hx'))
          (fun i x hx => by
            obtain ⟨_,_,hf⟩ := hbₙ
            obtain ⟨x',hx',e⟩ := (mem_verticesOf hz hc I R T C G hG hT.1.1 ht' x).mp
              (rel_typed hN hf.1.1 hx).2
            change EQ x.val (vertexSet hz hc I G hG)
            exact e.symm ▸ vertex_mem hz hc I G hG (hVI x' hx'))
          (fun _ _ _ _ h => (incl).injective h) (by
            intro x d hx
            constructor
            · intro h
              obtain ⟨a,b,ea,eb,h⟩ := (incl).rel_components_preimage hN hQ h
              exact ⟨b,eb,((incl).injective ea).symm ▸ h⟩
            · rintro ⟨c,rfl,hc⟩
              exact ((incl).rel_iff hN hQ _ _ _).mpr hc)
          (fun x y _ _ => (incl).rel_iff hN hQ Rₙ x y) hrecₙ
        exact record_unique hQ recQ (er ▸ jrec)
      have e := (j).injective eQ
      exact pull.mp (decode.mpr ⟨r,hr,e ▸ hq₀⟩)
  · exact ⟨fun h => False.elim (ha (hZsub a h)),fun h => False.elim (ha h.1)⟩

end Boffa.InternalCopiedRecordDecoder
