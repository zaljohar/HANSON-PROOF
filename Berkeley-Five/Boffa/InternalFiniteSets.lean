import Boffa.InternalVertexStage
import Boffa.InternalFiniteRangeFilter
import Boffa.InternalInfiniteCardinals
import Boffa.InternalSetNames

/-! Internally finite sets, including the ranges of internally finite
enumerations and their images under internally represented maps. -/
namespace Boffa.InternalFiniteSets

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalWellOrdering InternalChoice
  InternalFiniteSequences InternalRelationOperations InternalInfiniteCardinals
  InternalFiniteRangeUnion InternalFiniteRangeFilter InternalVertexStage

universe u
variable {M : Type u} {E : M → M → Prop}

def Enumerated (E : M → M → Prop) (w A : M) : Prop :=
  ∃ n f, E n w ∧ IsFunction E f n A ∧ IsRange E A f

theorem of_finite (hz : ZFModel E) {w A : M} (h : IsInternallyFinite E A w) :
    Enumerated E w A := by
  obtain ⟨n,hn,f,hf⟩ := h
  exact ⟨n,f,hn,hf.1.1,fun y => ⟨hf.2 y,fun ⟨_,hx⟩ => (rel_typed hz hf.1.1.1.1 hx).2⟩⟩

def leastPreimageFormula : Formula 4 :=
  (relAt 2 1 0).and (.all (.implies (.member 0 2) (relAt 3 0 1).neg))

theorem leastPreimage_spec (a : Fin 4 → M) :
    Realize E leastPreimageFormula a ↔
      Rel E (a 2) (a 1) (a 0) ∧ ∀ j, E j (a 1) → ¬ Rel E (a 2) j (a 0) := by
  simp only [leastPreimageFormula,realize_and,Realize,realize_relAt,realize_neg]
  rfl

theorem enumerated_injects (hz : ZFModel E) {A n f : M} (hn : IsOrdinal E n)
    (hf : IsFunction E f n A) (hA : IsRange E A f) : ∃ e, IsInjection E e A n := by
  let p : Fin 2 → M := extend f (extend n Fin.elim0)
  refine ⟨graph hz leastPreimageFormula p A n,?_⟩
  apply graph_injection hz
  · intro x y z _ hy hz' hxy hxz
    obtain ⟨hy',hyn⟩ := (leastPreimage_spec _).mp hxy
    obtain ⟨hz'',hzn⟩ := (leastPreimage_spec _).mp hxz
    rcases hn.2.2 y hy z hz' with h|h|h
    · exact (hzn y h hy').elim
    · exact h
    · exact (hyn z h hz'').elim
  · intro x hx
    obtain ⟨i,hi⟩ := (hA x).mp hx
    let φ : Formula 3 := relAt 2 0 1
    let a : Fin 2 → M := extend x (extend f Fin.elim0)
    obtain ⟨j,hj,_⟩ := definable_min hz n hn φ a
      ⟨i,(rel_typed hz hf.1.1 hi).1,(realize_relAt E _ _ _ _).mpr hi⟩
    refine ⟨j,hj.1,(leastPreimage_spec _).mpr ⟨(realize_relAt E _ _ _ _).mp hj.2.1,?_⟩⟩
    intro k hk hrel
    exact hj.2.2 k (hn.1 j hj.1 k hk) ((realize_relAt E _ _ _ _).mpr hrel) hk
  · intro x y z _ _ _ hx hy
    exact hf.1.2 z x y ((leastPreimage_spec _).mp hx).1 ((leastPreimage_spec _).mp hy).1

theorem finite_of_enumerated (hz : ZFModel E) (hc : Choice E) {A : M}
    (h : Enumerated E (omega hz) A) : IsInternallyFinite E A (omega hz) := by
  obtain ⟨n,f,hn,hf,hA⟩ := h
  have hn' : IsOrdinal E n := natural_isOrdinal hz hn
  obtain ⟨e,he⟩ := enumerated_injects hz hn' hf hA
  have hb : ¬ ∃ g, IsInjection E g (succ hz n) A := by
    rintro ⟨g,hg⟩
    exact natural_no_successor_injection hz hn
      ⟨compose hz g e (succ hz n) n,injection_compose hz hg he⟩
  obtain ⟨J,g,hJ,hsub,hg⟩ := exists_ordinal_bijection_of_bound hz hc A (isOrdinal_succ hz hn') hb
  have hs := succ_mem_omega hz hn
  have hJm : E J (omega hz) := by
    rcases ordinal_subset_initial hz hJ (isOrdinal_succ hz hn') hsub with h|h
    · exact h.symm ▸ hs
    · exact (omega_transitive hz) _ hs _ h
  exact ⟨J,hJm,g,hg⟩

theorem enumerated_sub (hz : ZFModel E) {X Y : M}
    (hf : Enumerated E (omega hz) X) (hYX : Subset E Y X) : Enumerated E (omega hz) Y := by
  obtain ⟨n,f,hn,hf,hX⟩ := hf
  obtain ⟨g,hg,hspec⟩ := exists_range_filter_on hz Y ((mem_omega hz _).mp hn)
    (InternalUnboundedFunctions.functionOn_of_function hf)
  obtain ⟨m,hm,hgf⟩ := hg
  exact ⟨m,g,(mem_omega hz _).mpr hm,hgf,fun x =>
    ⟨fun hx => (hspec x).mpr ⟨(hX x).mp (hYX x hx),hx⟩,fun h => ((hspec x).mp h).2⟩⟩

theorem enumerated_mono_codomain {f n X Y : M}
    (hf : IsFunction E f n X) (hXY : Subset E X Y) : IsFunction E f n Y :=
  ⟨⟨InternalSetNames.relation_mono hf.1.1 (fun _ h => h) hXY,hf.1.2⟩,hf.2⟩

theorem enumerated_union (hz : ZFModel E) {X Y : M}
    (hX : Enumerated E (omega hz) X) (hY : Enumerated E (omega hz) Y) :
    Enumerated E (omega hz) (binaryUnion hz X Y) := by
  obtain ⟨n,f,hn,hf,hfr⟩ := hX
  obtain ⟨m,g,hm,hg,hgr⟩ := hY
  let U := binaryUnion hz X Y
  have hf' := enumerated_mono_codomain hf (subset_binaryUnion_left hz X Y)
  have hg' := enumerated_mono_codomain hg (subset_binaryUnion_right hz X Y)
  obtain ⟨q,⟨k,hk,hq⟩,_,hr⟩ := exists_range_union hz
    (A := U) ⟨n,(mem_omega hz _).mp hn,hf'⟩ ⟨m,(mem_omega hz _).mp hm,hg'⟩
  exact ⟨k,q,(mem_omega hz _).mpr hk,hq,fun x =>
    (mem_binaryUnion hz x X Y).trans ((or_congr (hfr x) (hgr x)).trans (hr x).symm)⟩

theorem enumerated_image (hz : ZFModel E) {p X Y T : M}
    (hX : Enumerated E (omega hz) X) (hp : IsPartialFunction E p T Y)
    (htotal : ∀ x, E x X → ∃ y, Rel E p x y) :
    ∃ Z, Enumerated E (omega hz) Z ∧ ∀ z, E z Z ↔ ∃ x, E x X ∧ Rel E p x z := by
  obtain ⟨n,f,hn,hf,hfr⟩ := hX
  let q := compose hz f p n Y
  let Z := range hz q Y
  have hrel := compose_relation hz f p n Y
  have hspec z : E z Z ↔ ∃ x, E x X ∧ Rel E p x z := by
    rw [show Z = range hz q Y from rfl,isRange_range hz hrel]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨_,_,x,hfx,hpx⟩ := (rel_compose_raw hz f p n Y i z).mp hi
      exact ⟨x,(rel_typed hz hf.1.1 hfx).2,hpx⟩
    · rintro ⟨x,hx,hpx⟩
      obtain ⟨i,hi⟩ := (hfr x).mp hx
      exact ⟨i,(rel_compose_raw hz f p n Y i z).mpr
        ⟨(rel_typed hz hf.1.1 hi).1,(rel_typed hz hp.1 hpx).2,x,hi,hpx⟩⟩
  have hq : IsFunction E q n Y := by
    refine ⟨⟨hrel,?_⟩,?_⟩
    · intro i y z hy hz'
      obtain ⟨_,_,x,hfx,hpx⟩ := (rel_compose_raw hz f p n Y i y).mp hy
      obtain ⟨_,_,x',hfx',hpx'⟩ := (rel_compose_raw hz f p n Y i z).mp hz'
      have e := hf.1.2 i x x' hfx hfx'
      exact hp.2 x y z hpx (e.symm ▸ hpx')
    · intro i hi
      obtain ⟨x,hx⟩ := hf.2 i hi
      obtain ⟨y,hy⟩ := htotal x ((rel_typed hz hf.1.1 hx).2)
      exact ⟨y,(rel_compose_raw hz f p n Y i y).mpr ⟨hi,(rel_typed hz hp.1 hy).2,x,hx,hy⟩⟩
  exact ⟨Z,⟨n,q,hn,function_to_range hz hq,isRange_range hz hrel⟩,hspec⟩

end Boffa.InternalFiniteSets
