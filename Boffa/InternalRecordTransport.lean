import Boffa.InternalSupportedRecords
import Boffa.InitialEmbeddingTermCodes

namespace Boffa.InternalGraphRecords

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalUnboundedFunctions

universe u v
variable {M : Type u} {N : Type v} {E : M → M → Prop} {F : N → N → Prop}
variable (j : InitialEmbedding E F) (hz : ZFModel E) (hF : ZFModel F)

theorem map_pack (n m D J K L P : M) :
    j (pack hz n m D J K L P) = pack hF (j n) (j m) (j D) (j J) (j K) (j L) (j P) := by
  simp only [pack,j.map_orderedPair hz hF]

include hz hF in
theorem mask_mapped {P n : M} {S : M → M → Prop} {S' : N → N → Prop}
    (h : ExactMask E P n S)
    (hS : ∀ i d, S' i d ↔ ∃ k c, i = j k ∧ d = j c ∧ S k c) :
    ExactMask F (j P) (j n) S' := by
  refine ⟨?_,?_⟩
  · intro z hz'
    obtain ⟨p,hp,rfl⟩ := j.members P z hz'
    obtain ⟨i,hi,d,hd⟩ := h.1 p hp
    exact ⟨j i,(j.mem_iff i n).mpr hi,j d,(j.orderedPair_iff hz hF p i d).mpr hd⟩
  · intro i d
    constructor
    · intro hd
      obtain ⟨k,c,rfl,rfl,hk⟩ := j.rel_components_preimage hz hF hd
      exact (hS (j k) (j c)).mpr ⟨k,c,rfl,rfl,(h.2 k c).mp hk⟩
    · intro hd
      obtain ⟨k,c,rfl,rfl,hk⟩ := (hS i d).mp hd
      exact (j.rel_iff hz hF P k c).mpr ((h.2 k c).mpr hk)

def TupleTransport (j : InitialEmbedding E F) (v : M → N) (a : M) (a' : N) : Prop :=
  ∀ i y, Rel F a' i y ↔ ∃ k x, i = j k ∧ y = v x ∧ Rel E a k x

theorem record_mapped {I R T a b p : M} {R' T' a' b' : N} (v : M → N)
    (ha : TupleTransport j v a a') (hb : TupleTransport j v b b')
    (haI : ∀ i x, Rel E a i x → E x I) (hbI : ∀ i x, Rel E b i x → E x I)
    (hv : ∀ x y, E x I → E y I → v x = v y → x = y)
    (hT : ∀ x d, E x I → (Rel F T' (v x) d ↔ ∃ c, d = j c ∧ Rel E T x c))
    (hR : ∀ x y, E x I → E y I → (Rel F R' (v x) (v y) ↔ Rel E R x y))
    (hp : Record hz R T a b p) : Record hF R' T' a' b' (j p) := by
  obtain ⟨n,m,D,J,K,L,P,rfl,hn,hm,hD,hJ,hK,hL,hP⟩ := hp
  have dom {s : M} {s' : N} {k : M} (hs : TupleTransport j v s s') (hk : IsDomain E k s) :
      IsDomain F (j k) s' := by
    intro i
    constructor
    · intro hi
      obtain ⟨l,hl,rfl⟩ := j.members k i hi
      obtain ⟨x,hx⟩ := (hk l).mp hl
      exact ⟨v x,(hs _ _).mpr ⟨l,x,rfl,rfl,hx⟩⟩
    · rintro ⟨y,hy⟩
      obtain ⟨l,x,rfl,rfl,hx⟩ := (hs i y).mp hy
      exact (j.mem_iff l k).mpr ((hk l).mpr ⟨x,hx⟩)
  have colors (i d : N) :
      ColorSample F T' a' i d ↔ ∃ k c, i = j k ∧ d = j c ∧ ColorSample E T a k c := by
    constructor
    · rintro ⟨y,hy,hd⟩
      obtain ⟨k,x,rfl,rfl,hx⟩ := (ha i y).mp hy
      obtain ⟨c,rfl,hc⟩ := (hT x d (haI k x hx)).mp hd
      exact ⟨k,c,rfl,rfl,x,hx,hc⟩
    · rintro ⟨k,c,rfl,rfl,x,hx,hc⟩
      exact ⟨v x,(ha _ _).mpr ⟨k,x,rfl,rfl,hx⟩,(hT x _ (haI k x hx)).mpr ⟨c,rfl,hc⟩⟩
  have edges {b : M} {b' : N} (hb : TupleTransport j v b b')
      (hbI : ∀ i x, Rel E b i x → E x I) (i d : N) :
      EdgeSample F R' a' b' i d ↔ ∃ k l, i = j k ∧ d = j l ∧ EdgeSample E R a b k l := by
    constructor
    · rintro ⟨x,y,hx,hy,hxy⟩
      obtain ⟨k,u,rfl,rfl,hu⟩ := (ha i x).mp hx
      obtain ⟨l,w,rfl,rfl,hw⟩ := (hb d y).mp hy
      exact ⟨k,l,rfl,rfl,u,w,hu,hw,(hR u w (haI k u hu) (hbI l w hw)).mp hxy⟩
    · rintro ⟨k,l,rfl,rfl,u,w,hu,hw,huw⟩
      exact ⟨v u,v w,(ha _ _).mpr ⟨k,u,rfl,rfl,hu⟩,(hb _ _).mpr ⟨l,w,rfl,rfl,hw⟩,
        (hR u w (haI k u hu) (hbI l w hw)).mpr huw⟩
  have eqs {b : M} {b' : N} (hb : TupleTransport j v b b')
      (hbI : ∀ i x, Rel E b i x → E x I) (i d : N) :
      EqualitySample F a' b' i d ↔ ∃ k l, i = j k ∧ d = j l ∧ EqualitySample E a b k l := by
    constructor
    · rintro ⟨x,hx,hy⟩
      obtain ⟨k,u,rfl,rfl,hu⟩ := (ha i x).mp hx
      obtain ⟨l,w,rfl,he,hw⟩ := (hb d (v u)).mp hy
      have eq := hv u w (haI k u hu) (hbI l w hw) he
      exact ⟨k,l,rfl,rfl,u,hu,eq.symm ▸ hw⟩
    · rintro ⟨k,l,rfl,rfl,u,hu,hw⟩
      exact ⟨v u,(ha _ _).mpr ⟨k,u,rfl,rfl,hu⟩,(hb _ _).mpr ⟨l,u,rfl,rfl,hw⟩⟩
  exact ⟨j n,j m,j D,j J,j K,j L,j P,map_pack j hz hF _ _ _ _ _ _ _,
    dom ha hn,dom hb hm,mask_mapped j hz hF hD colors,mask_mapped j hz hF hJ (eqs ha haI),
    mask_mapped j hz hF hK (edges ha haI),mask_mapped j hz hF hL (eqs hb hbI),
    mask_mapped j hz hF hP (edges hb hbI)⟩

theorem record_reflected (R T a b p : M) :
    Record hF (j R) (j T) (j a) (j b) (j p) → Record hz R T a b p := by
  rintro ⟨n,m,D,J,K,L,P,hp,hn,hm,hD,hJ,hK,hL,hP⟩
  have pair {p : M} {x y : N} (h : j p = orderedPair hF x y) :
      ∃ a b, x = j a ∧ y = j b ∧ p = orderedPair hz a b := by
    obtain ⟨a,b,ha,hb,hp⟩ := j.orderedPair_components_preimage hz hF
      ((isOrderedPair_iff hF _ _ _).mpr h)
    exact ⟨a,b,ha,hb,(isOrderedPair_iff hz _ _ _).mp hp⟩
  obtain ⟨nm,rest,hnm,hrest,houter⟩ := pair hp
  obtain ⟨n',m',rfl,rfl,en⟩ := pair hnm.symm
  obtain ⟨D',S,rfl,hS,er⟩ := pair hrest.symm
  obtain ⟨JK,LP,hJK,hLP,es⟩ := pair hS.symm
  obtain ⟨J',K',rfl,rfl,ej⟩ := pair hJK.symm
  obtain ⟨L',P',rfl,rfl,el⟩ := pair hLP.symm
  have dom (s k : M) (h : IsDomain F (j k) (j s)) : IsDomain E k s := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (h (j x)).mp ((j.mem_iff x k).mpr hx)
      obtain ⟨x',y',e,_,hxy⟩ := j.rel_components_preimage hz hF hy
      exact ⟨y',(j.injective e).symm ▸ hxy⟩
    · rintro ⟨y,hy⟩
      exact (j.mem_iff x k).mp ((h (j x)).mpr ⟨j y,(j.rel_iff hz hF s x y).mpr hy⟩)
  have mask {P n : M} {S : M → M → Prop} {S' : N → N → Prop}
      (h : ExactMask F (j P) (j n) S')
      (spec : ∀ i d, S' (j i) (j d) ↔ S i d) : ExactMask E P n S := by
    constructor
    · intro p hp
      obtain ⟨i,hi,y,hy⟩ := h.1 (j p) ((j.mem_iff p P).mpr hp)
      obtain ⟨i',y',rfl,rfl,hp⟩ := j.orderedPair_components_preimage hz hF hy
      exact ⟨i',(j.mem_iff i' n).mp hi,y',hp⟩
    · intro i d
      exact (j.rel_iff hz hF P i d).symm.trans ((h.2 (j i) (j d)).trans (spec i d))
  have color (i d : M) : ColorSample F (j T) (j a) (j i) (j d) ↔ ColorSample E T a i d := by
    constructor
    · rintro ⟨x,hx,hd⟩
      obtain ⟨i',x',e,rfl,ha⟩ := j.rel_components_preimage hz hF hx
      exact ⟨x',(j.injective e).symm ▸ ha,(j.rel_iff hz hF T x' d).mp hd⟩
    · rintro ⟨x,hx,hd⟩
      exact ⟨j x,(j.rel_iff hz hF a i x).mpr hx,(j.rel_iff hz hF T x d).mpr hd⟩
  have edge (s i d : M) : EdgeSample F (j R) (j a) (j s) (j i) (j d) ↔ EdgeSample E R a s i d := by
    constructor
    · rintro ⟨x,y,hx,hy,hxy⟩
      obtain ⟨i',x',ei,rfl,hx'⟩ := j.rel_components_preimage hz hF hx
      obtain ⟨d',y',ed,rfl,hy'⟩ := j.rel_components_preimage hz hF hy
      exact ⟨x',y',(j.injective ei).symm ▸ hx',(j.injective ed).symm ▸ hy',
        (j.rel_iff hz hF R x' y').mp hxy⟩
    · rintro ⟨x,y,hx,hy,hxy⟩
      exact ⟨j x,j y,(j.rel_iff hz hF a i x).mpr hx,(j.rel_iff hz hF s d y).mpr hy,
        (j.rel_iff hz hF R x y).mpr hxy⟩
  have eq (s i d : M) : EqualitySample F (j a) (j s) (j i) (j d) ↔ EqualitySample E a s i d := by
    constructor
    · rintro ⟨x,hx,hy⟩
      obtain ⟨i',x',ei,rfl,hx'⟩ := j.rel_components_preimage hz hF hx
      exact ⟨x',(j.injective ei).symm ▸ hx',(j.rel_iff hz hF s d x').mp hy⟩
    · rintro ⟨x,hx,hy⟩
      exact ⟨j x,(j.rel_iff hz hF a i x).mpr hx,(j.rel_iff hz hF s d x).mpr hy⟩
  refine ⟨n',m',D',J',K',L',P',?_,dom a n' hn,dom b m' hm,mask hD color,
    mask hJ (eq a),mask hK (edge a),mask hL (eq b),mask hP (edge b)⟩
  simpa only [pack,en,er,es,ej,el] using houter

end Boffa.InternalGraphRecords
