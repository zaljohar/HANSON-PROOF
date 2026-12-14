import Boffa.InternalFiniteOrbits
import Boffa.InternalTupleDomains

/-! Each tuple record is a finite nest of ordered pairs. Its masks are
actual relations of internal indices. Only the input tuple's colors
occur in the color mask. -/
namespace Boffa.InternalGraphRecords

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalVertexStage InternalStageMatching InternalFiniteOrbits

universe u
variable {M : Type u} {E : M → M → Prop}

def ColorSample (E : M → M → Prop) (T a i d : M) : Prop :=
  ∃ x, Rel E a i x ∧ Rel E T x d

def EdgeSample (E : M → M → Prop) (R a b i j : M) : Prop :=
  ∃ x y, Rel E a i x ∧ Rel E b j y ∧ Rel E R x y

def EqualitySample (E : M → M → Prop) (a b i j : M) : Prop :=
  ∃ x, Rel E a i x ∧ Rel E b j x

def colorSampleAt {n} (T a i d : Fin n) : Formula n :=
  ((relAt a.succ i.succ 0).and (relAt T.succ 0 d.succ)).exists_

def edgeSampleAt {n} (R a b i j : Fin n) : Formula n :=
  ((relAt a.succ.succ i.succ.succ 1).and
    ((relAt b.succ.succ j.succ.succ 0).and (relAt R.succ.succ 1 0))).exists_.exists_

def equalitySampleAt {n} (a b i j : Fin n) : Formula n :=
  ((relAt a.succ i.succ 0).and (relAt b.succ j.succ 0)).exists_

theorem realize_colorSampleAt {n} (T a i d : Fin n) (e : Fin n → M) :
    Realize E (colorSampleAt T a i d) e ↔ ColorSample E (e T) (e a) (e i) (e d) := by
  simp only [colorSampleAt,ColorSample,realize_and,realize_relAt,realize_exists]
  rfl

theorem realize_edgeSampleAt {n} (R a b i j : Fin n) (e : Fin n → M) :
    Realize E (edgeSampleAt R a b i j) e ↔ EdgeSample E (e R) (e a) (e b) (e i) (e j) := by
  simp only [edgeSampleAt,EdgeSample,realize_and,realize_relAt,realize_exists]
  rfl

theorem realize_equalitySampleAt {n} (a b i j : Fin n) (e : Fin n → M) :
    Realize E (equalitySampleAt a b i j) e ↔ EqualitySample E (e a) (e b) (e i) (e j) := by
  simp only [equalitySampleAt,EqualitySample,realize_and,realize_relAt,realize_exists]
  rfl

def ExactMask (E : M → M → Prop) (P n : M) (spec : M → M → Prop) : Prop :=
  IsRelationOn E P n ∧ ∀ i j, Rel E P i j ↔ spec i j

def exactMaskAt {k} (P n : Fin k) (φ : Formula (k + 2)) : Formula k :=
  (relationOnFormula.rename (binaryVars P n)).and
    (.all (.all ((relAt P.succ.succ 1 0).iff φ)))

theorem realize_exactMaskAt {k} (P n : Fin k) (φ : Formula (k + 2)) (e : Fin k → M) :
    Realize E (exactMaskAt P n φ) e ↔
      ExactMask E (e P) (e n) (fun i j => Realize E φ (extend j (extend i e))) := by
  simp only [exactMaskAt,ExactMask,realize_and,realize_rename,realize_relationOnFormula,
    Realize,realize_iff,realize_relAt]
  rfl

theorem exactMask_unique (hz : ZFModel E) {P P' n n' : M} {spec : M → M → Prop}
    (hP : ExactMask E P n spec) (hP' : ExactMask E P' n' spec) : P = P' :=
  graph_ext_on hz hP.1 hP'.1 (fun i j => (hP.2 i j).trans (hP'.2 i j).symm)

def Fields (E : M → M → Prop) (R T a b n m D J K L P : M) : Prop :=
  IsDomain E n a ∧ IsDomain E m b ∧
  ExactMask E D n (ColorSample E T a) ∧
  ExactMask E J n (EqualitySample E a a) ∧
  ExactMask E K n (EdgeSample E R a a) ∧
  ExactMask E L n (EqualitySample E a b) ∧
  ExactMask E P n (EdgeSample E R a b)

def fieldsAt {k} (R T a b n m D J K L P : Fin k) : Formula k :=
  let color := exactMaskAt D n (colorSampleAt T.succ.succ a.succ.succ 1 0)
  let same := exactMaskAt J n (equalitySampleAt a.succ.succ a.succ.succ 1 0)
  let edge := exactMaskAt K n (edgeSampleAt R.succ.succ a.succ.succ a.succ.succ 1 0)
  let across := exactMaskAt L n (equalitySampleAt a.succ.succ b.succ.succ 1 0)
  let acrossEdge := exactMaskAt P n (edgeSampleAt R.succ.succ a.succ.succ b.succ.succ 1 0)
  (domainAt n a).and ((domainAt m b).and
    (color.and (same.and (edge.and (across.and acrossEdge)))))

theorem realize_fieldsAt {k} (R T a b n m D J K L P : Fin k) (e : Fin k → M) :
    Realize E (fieldsAt R T a b n m D J K L P) e ↔
      Fields E (e R) (e T) (e a) (e b) (e n) (e m) (e D) (e J) (e K) (e L) (e P) := by
  simp only [fieldsAt,Fields,realize_and,realize_domainAt,realize_exactMaskAt,
    realize_colorSampleAt,realize_equalitySampleAt,realize_edgeSampleAt]
  rfl

noncomputable def pack (hz : ZFModel E) (n m D J K L P : M) : M :=
  orderedPair hz (orderedPair hz n m)
    (orderedPair hz D (orderedPair hz (orderedPair hz J K) (orderedPair hz L P)))

def Record (hz : ZFModel E) (R T a b p : M) : Prop :=
  ∃ n m D J K L P, p = pack hz n m D J K L P ∧ Fields E R T a b n m D J K L P

/-- Slots `[p,a,b,R,T]`. The witnesses include each ordered subpair. -/
def recordFormula : Formula 5 :=
  let pairs : Formula 17 := (orderedPairAt 11 10 9).and
    ((orderedPairAt 8 7 5).and ((orderedPairAt 6 4 3).and ((orderedPairAt 2 8 6).and
      ((orderedPairAt 1 0 2).and (orderedPairAt 12 11 1)))))
  let body := pairs.and (fieldsAt 15 16 13 14 10 9 0 7 5 4 3)
  body.exists_.exists_.exists_.exists_.exists_.exists_.exists_.exists_.exists_.exists_.exists_.exists_

theorem realize_recordFormula (hz : ZFModel E) (p a b R T : M) :
    Realize E recordFormula (extend p (extend a (extend b (extend R (extend T Fin.elim0))))) ↔
      Record hz R T a b p := by
  simp only [recordFormula,realize_exists,realize_and,realize_orderedPairAt,
    isOrderedPair_iff hz,realize_fieldsAt,and_assoc]
  change (∃ N n m J' J L' K L P X Y D,
    N = orderedPair hz n m ∧ J' = orderedPair hz J K ∧ L' = orderedPair hz L P ∧
      X = orderedPair hz J' L' ∧ Y = orderedPair hz D X ∧ p = orderedPair hz N Y ∧
      Fields E R T a b n m D J K L P) ↔ _
  constructor
  · rintro ⟨_,n,m,_,J,_,K,L,P,_,_,D,rfl,rfl,rfl,rfl,rfl,hp,h⟩
    exact ⟨n,m,D,J,K,L,P,hp,h⟩
  · rintro ⟨n,m,D,J,K,L,P,rfl,h⟩
    exact ⟨_,n,m,_,J,_,K,L,P,_,_,D,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

theorem pack_injective (hz : ZFModel E) {n m D J K L P n' m' D' J' K' L' P' : M} :
    pack hz n m D J K L P = pack hz n' m' D' J' K' L' P' →
      n = n' ∧ m = m' ∧ D = D' ∧ J = J' ∧ K = K' ∧ L = L' ∧ P = P' := by
  simp only [pack,orderedPair_eq_iff]
  rintro ⟨⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem record_unique (hz : ZFModel E) {R T a b p p' : M}
    (hp : Record hz R T a b p) (hp' : Record hz R T a b p') : p = p' := by
  obtain ⟨n,m,D,J,K,L,P,rfl,h⟩ := hp
  obtain ⟨n',m',D',J',K',L',P',rfl,h'⟩ := hp'
  obtain ⟨hd,hm,hD,hJ,hK,hL,hP⟩ := h
  obtain ⟨hd',hm',hD',hJ',hK',hL',hP'⟩ := h'
  rw [domain_unique hz hd hd',domain_unique hz hm hm',exactMask_unique hz hD hD',
    exactMask_unique hz hJ hJ',exactMask_unique hz hK hK',exactMask_unique hz hL hL',
    exactMask_unique hz hP hP']

theorem agreement_of_record (hz : ZFModel E) {R T a a' b p n m U : M}
    (ha : IsFunction E a n U) (ha' : IsFunction E a' m U) (hb : IsFunctional E b)
    (h₁ : Record hz R T a b p) (h₂ : Record hz R T a' b p) :
    n = m ∧ Agreement E R T a a' b := by
  obtain ⟨k,l,D,J,K,L,P,e₁,hd,_,hD,hJ,hK,hL,hP⟩ := h₁
  obtain ⟨k',l',D',J',K',L',P',e₂,hd',_,hD',hJ',hK',hL',hP'⟩ := h₂
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := pack_injective hz (e₁.symm.trans e₂)
  have dom {a n : M} (h : IsFunction E a n U) : IsDomain E n a :=
    fun i => ⟨h.2 i,fun ⟨x,hx⟩ => (rel_typed hz h.1.1 hx).1⟩
  refine ⟨(domain_unique hz (dom ha) hd).trans (domain_unique hz hd' (dom ha')),?_⟩
  have color {s i x d : M} (hf : IsFunctional E s) (hx : Rel E s i x) :
      ColorSample E T s i d ↔ Rel E T x d := by
    exact ⟨fun ⟨y,hy,h⟩ => (hf i y x hy hx) ▸ h,fun h => ⟨x,hx,h⟩⟩
  have edge {s t i j x y : M} (hs : IsFunctional E s) (ht : IsFunctional E t)
      (hx : Rel E s i x) (hy : Rel E t j y) :
      EdgeSample E R s t i j ↔ Rel E R x y := by
    exact ⟨fun ⟨z,w,hz',hw,h⟩ => (hs i z x hz' hx) ▸ (ht j w y hw hy) ▸ h,
      fun h => ⟨x,y,hx,hy,h⟩⟩
  have eq {s t i j x y : M} (hs : IsFunctional E s) (ht : IsFunctional E t)
      (hx : Rel E s i x) (hy : Rel E t j y) :
      EqualitySample E s t i j ↔ x = y := by
    constructor
    · rintro ⟨z,hz',hz''⟩
      exact (hs i x z hx hz').trans (ht j z y hz'' hy)
    · rintro rfl
      exact ⟨x,hx,hy⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro x y d ⟨i,hx,hy⟩
    exact (color ha.1.2 hx).symm.trans ((hD.2 i d).symm.trans
      ((hD'.2 i d).trans (color ha'.1.2 hy)))
  · rintro x y z w ⟨i,hx,hy⟩ ⟨j,hz',hw⟩
    exact (eq ha.1.2 ha.1.2 hx hz').symm.trans ((hJ.2 i j).symm.trans
      ((hJ'.2 i j).trans (eq ha'.1.2 ha'.1.2 hy hw)))
  · rintro x y z w ⟨i,hx,hy⟩ ⟨j,hz',hw⟩
    exact (edge ha.1.2 ha.1.2 hx hz').symm.trans ((hK.2 i j).symm.trans
      ((hK'.2 i j).trans (edge ha'.1.2 ha'.1.2 hy hw)))
  · rintro x y z ⟨i,hx,hy⟩ ⟨j,hz'⟩
    exact (eq ha.1.2 hb hx hz').symm.trans ((hL.2 i j).symm.trans
      ((hL'.2 i j).trans (eq ha'.1.2 hb hy hz')))
  · rintro x y z ⟨i,hx,hy⟩ ⟨j,hz'⟩
    exact (edge ha.1.2 hb hx hz').symm.trans ((hP.2 i j).symm.trans
      ((hP'.2 i j).trans (edge ha'.1.2 hb hy hz')))

end Boffa.InternalGraphRecords
