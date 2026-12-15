import Boffa.BerkeleyInternalDecision

/-!
# Section 5. Internal product of measures

A member of the ordered product contains a large set of large sections.
We construct the product by Separation. Its small-color homogeneity yields
countable completeness when the color domain includes ω. This avoids
selecting witnesses from an internally infinite sequence of large sections.
-/
namespace Berkeley.Tensor
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalFiniteSequences InternalOmega InternalOrdinals InternalFreeUltrafilter
  InternalRelationOperations InternalUltrafilterTrees InternalTreePureDecision
  InternalFormulaCodes
universe u
variable {M : Type u} {E : M → M → Prop}

structure Good (hz : ZFModel E) (D A U : M) : Prop where
  proper : Proper E A (fun x => E x U)
  homogeneous : ∀ f, IsFunction E f A (power hz D) →
    ∃ c a, E c (power hz D) ∧ E a U ∧ ∀ x, E x a → Rel E f x c

variable (hz : ZFModel E) {D A B U V W C : M}

theorem good_seed (hC : ∀ f, E f C ↔ IsFunction E f D (numeral hz 3))
    (hU : Derived E hz A C U) : Good hz D A U :=
  ⟨hU.free.proper,power_homogeneous hz hC hU⟩

def IsTensor (hz : ZFModel E) (A B U V W : M) : Prop :=
  ∀ R, E R W ↔ Subset E R (product hz A B) ∧
    ∃ X, E X U ∧ ∀ x, E x X → ∃ Y, E Y V ∧ ∀ y, E y Y → Rel E R x y

theorem exists_tensor (A B U V : M) : ∃ W, IsTensor hz A B U V W := by
  let φ : Formula 3 := .exists_ (.and (.member 0 2)
    (.all (.implies (.member 0 1) (.exists_ (.and (.member 0 5)
      (.all (.implies (.member 0 1) (relAt 4 2 0))))))))
  obtain ⟨W,hW⟩ := hz.separation 2 φ (params2 U V) (power hz (product hz A B))
  refine ⟨W,fun R => ?_⟩
  rw [hW R,mem_power hz]
  simp only [φ,realize_exists,realize_and,Realize,realize_relAt]
  rfl

theorem proper_tensor (hu : Proper E A (fun x => E x U))
    (hv : Proper E B (fun x => E x V)) (hw : IsTensor hz A B U V W) :
    Proper E (product hz A B) (fun x => E x W) := by
  refine ⟨fun R h => ((hw R).mp h).1,?_,?_,?_,?_⟩
  · refine (hw _).mpr ⟨fun _ h => h,A,hu.whole,fun x hx => ⟨B,hv.whole,?_⟩⟩
    intro y hy
    exact (rel_iff_mem_orderedPair hz _ _ _).mpr ((mem_product hz _ _ _).mpr ⟨x,hx,y,hy,rfl⟩)
  · intro R h
    obtain ⟨_,X,hX,k⟩ := (hw _).mp h
    obtain ⟨x,hx⟩ := hu.nonempty _ hX
    obtain ⟨Y,hY,hxy⟩ := k x hx
    obtain ⟨y,hy⟩ := hv.nonempty _ hY
    exact ⟨_,(rel_iff_mem_orderedPair hz _ _ _).mp (hxy y hy)⟩
  · intro R S h hRS hs
    obtain ⟨_,X,hX,k⟩ := (hw _).mp h
    refine (hw _).mpr ⟨hs,X,hX,?_⟩
    intro x hx
    obtain ⟨Y,hY,hxy⟩ := k x hx
    exact ⟨Y,hY,fun y hy => (rel_iff_mem_orderedPair hz _ _ _).mpr (hRS _ ((rel_iff_mem_orderedPair hz _ _ _).mp (hxy y hy)))⟩
  · intro R S hR hS
    obtain ⟨hr,X,hX,k⟩ := (hw _).mp hR
    obtain ⟨_,X',hX',k'⟩ := (hw _).mp hS
    obtain ⟨Z,hZ,zx,zx'⟩ := hu.refineBoth _ _ hX hX'
    obtain ⟨I,hI⟩ := exists_meet hz R S
    have hir : Subset E I R := fun x hx => ((hI x).mp hx).1
    refine ⟨I,(hw _).mpr ⟨fun x hx => hr _ (hir x hx),Z,hZ,?_⟩,hir,
      fun x hx => ((hI x).mp hx).2⟩
    intro x hx
    obtain ⟨Y,hY,hxy⟩ := k x (zx x hx)
    obtain ⟨Y',hY',hxy'⟩ := k' x (zx' x hx)
    obtain ⟨L,hL,ly,ly'⟩ := hv.refineBoth _ _ hY hY'
    refine ⟨L,hL,fun y hy => (rel_iff_mem_orderedPair hz _ _ _).mpr ((hI _).mpr ⟨?_,?_⟩)⟩
    · exact (rel_iff_mem_orderedPair hz _ _ _).mp (hxy y (ly y hy))
    · exact (rel_iff_mem_orderedPair hz _ _ _).mp (hxy' y (ly' y hy))

private def valueAt {n} (f x y c : Fin n) : Formula n :=
  .exists_ (.and (orderedPairAt 0 x.succ y.succ) (relAt f.succ 0 c.succ))

private theorem valueAt_spec {n} (f x y c : Fin n) (a : Fin n → M) :
    Realize E (valueAt f x y c) a ↔ Rel E (a f) (orderedPair hz (a x) (a y)) (a c) := by
  simp only [valueAt,realize_exists,realize_and,realize_orderedPairAt,realize_relAt,
    isOrderedPair_iff hz]
  change (∃ z, z = orderedPair hz (a x) (a y) ∧ Rel E (a f) z (a c)) ↔ _
  rw [exists_eq_left]

private def major : Formula 4 :=
  .exists_ (.and (.member 0 4) (.all (.implies (.member 0 1) (valueAt 4 2 0 3))))

private theorem major_spec (x c f V : M) :
    Realize E major (extend x (extend c (params2 f V))) ↔
      ∃ Y, E Y V ∧ ∀ y, E y Y → Rel E f (orderedPair hz x y) c := by
  simp only [major,realize_exists,realize_and,Realize,valueAt_spec hz]
  rfl

/-- Propagate a color backwards by one coordinate using its unique
large fiber. The collecting graph is a function by uniqueness. -/
theorem good_tensor (hu : Good hz D A U) (hv : Good hz D B V)
    (hw : IsTensor hz A B U V W) : Good hz D (product hz A B) W := by
  refine ⟨proper_tensor hz hu.proper hv.proper hw,?_⟩
  intro f hf
  have hmaj : IsFunction E (graph hz major (params2 f V) A (power hz D)) A (power hz D) := by
    apply graph_function hz
    · intro x a b _ _ _ ha hb
      obtain ⟨Y,hY,hy⟩ := (major_spec hz _ _ _ _).mp ha
      obtain ⟨Z,hZ,hz'⟩ := (major_spec hz _ _ _ _).mp hb
      obtain ⟨L,hL,ly,lz⟩ := hv.proper.refineBoth Y Z hY hZ
      obtain ⟨y,hly⟩ := hv.proper.nonempty _ hL
      exact hf.1.2 _ a b (hy y (ly y hly)) (hz' y (lz y hly))
    · intro x hx
      let p : Formula 4 := valueAt 2 3 0 1
      have hsection : IsFunction E (graph hz p (params2 f x) B (power hz D)) B (power hz D) := by
        apply graph_function hz
        · intro y a b _ _ _ ha hb
          exact hf.1.2 _ a b ((valueAt_spec hz _ _ _ _ _).mp ha)
            ((valueAt_spec hz _ _ _ _ _).mp hb)
        · intro y hy
          obtain ⟨v,hv'⟩ := hf.2 (orderedPair hz x y) ((mem_product hz _ _ _).mpr ⟨x,hx,y,hy,rfl⟩)
          exact ⟨v,(rel_typed hz hf.1.1 hv').2,(valueAt_spec hz _ _ _ _ _).mpr hv'⟩
      obtain ⟨c,Y,hc,hY,k⟩ := hv.homogeneous _ hsection
      refine ⟨c,hc,(major_spec hz _ _ _ _).mpr ⟨Y,hY,?_⟩⟩
      exact fun y hy => (valueAt_spec hz _ _ _ _ _).mp
        ((rel_graph hz _ _ _ _ _ _).mp (k y hy)).2.2
  obtain ⟨c,X,hc,hX,k⟩ := hu.homogeneous _ hmaj
  obtain ⟨R,hR⟩ := hz.separation 2 (relAt 1 0 2) (params2 f c) (product hz A B)
  have spec (z : M) : E z R ↔ E z (product hz A B) ∧ Rel E f z c :=
    (hR z).trans (and_congr_right (fun _ => realize_relAt _ _ _ _ _))
  refine ⟨c,R,hc,(hw _).mpr ⟨fun z h => ((spec z).mp h).1,X,hX,?_⟩,
    fun z h => ((spec z).mp h).2⟩
  intro x hx
  obtain ⟨Y,hY,hy⟩ := (major_spec hz _ _ _ _).mp ((rel_graph hz _ _ _ _ _ _).mp (k x hx)).2.2
  refine ⟨Y,hY,fun y h => (rel_iff_mem_orderedPair hz _ _ _).mpr ?_⟩
  exact (spec _).mpr ⟨(rel_typed hz hf.1.1 (hy y h)).1,hy y h⟩

private def traceAt {n} (f i x : Fin n) : Formula n :=
  .exists_ (.and (relAt f.succ i.succ 0) (.member x.succ 0))

private theorem traceAt_spec {n} (f i x : Fin n) (a : Fin n → M) :
    Realize E (traceAt f i x) a ↔ ∃ Z, Rel E (a f) (a i) Z ∧ E (a x) Z := by
  simp only [traceAt,realize_exists,realize_and,realize_relAt,Realize]
  rfl

/-- Each point is colored by the indices of large sets that contain it. -/
theorem complete (hu : Good hz D A U) (hD : Subset E (omega hz) D)
    (f : M) (hf : IsFunction E f (omega hz) U) :
    ∃ a, E a U ∧ ∀ n b, Rel E f n b → Subset E a b := by
  let φ : Formula 4 := .all (.iff (.member 0 2) (.and (.member 0 3) (traceAt 4 0 1)))
  let p := params2 D f
  have spec (x Y : M) : Realize E φ (extend x (extend Y p)) ↔
      ∀ i, E i Y ↔ E i D ∧ ∃ Z, Rel E f i Z ∧ E x Z := by
    simp only [φ,Realize,realize_iff,realize_and,traceAt_spec]
    rfl
  have hg : IsFunction E (graph hz φ p A (power hz D)) A (power hz D) := by
    apply graph_function hz
    · intro x Y Z _ _ _ hY hZ
      exact hz.extensionality Y Z (fun i =>
        ((spec _ _).mp hY i).trans ((spec _ _).mp hZ i).symm)
    · intro x _
      obtain ⟨Y,hY⟩ := hz.separation 2 (traceAt 1 0 2) (params2 f x) D
      refine ⟨Y,(mem_power hz _ _).mpr (fun i hi => ((hY i).mp hi).1),
        (spec _ _).mpr ?_⟩
      intro i
      rw [hY i,traceAt_spec]
      rfl
  obtain ⟨c,a,_,ha,h⟩ := hu.homogeneous _ hg
  have code (x : M) (hx : E x a) (i : M) :
      E i c ↔ E i D ∧ ∃ Z, Rel E f i Z ∧ E x Z :=
    (spec x c).mp ((rel_graph hz _ _ _ _ _ _).mp (h x hx)).2.2 i
  refine ⟨a,ha,?_⟩
  intro i b hib x hx
  obtain ⟨hi,hb⟩ := rel_typed hz hf.1.1 hib
  obtain ⟨r,hr,hra,hrb⟩ := hu.proper.refineBoth _ _ ha hb
  obtain ⟨y,hy⟩ := hu.proper.nonempty _ hr
  have hic := (code y (hra _ hy) i).mpr ⟨hD i hi,b,hib,hrb _ hy⟩
  obtain ⟨_,Z,hZ,hxZ⟩ := (code x hx i).mp hic
  exact hf.1.2 i Z b hZ hib ▸ hxZ

/-- Any internally represented tensor with the two closure properties
admits uniform direct decision for regular-open codes. -/
theorem decide {t T f B : M} (hu : Good hz D A U) (hD : Subset E (omega hz) D)
    (hT : IsTree E A U (finiteSequences hz A) t T) (hf : IsFunction E f D B)
    (hreg : ∀ d r, E d D → Rel E f d r → RegularCode hz A U (finiteSequences hz A) r) :
    ∃ Q Y, IsTree E A U (finiteSequences hz A) t Q ∧ Subset E Q T ∧
      Decides hz A U (finiteSequences hz A) D f t Q Y :=
  uniform_internal hz hu.proper (complete hz hu hD) hu.homogeneous hT hf hreg

end Berkeley.Tensor
