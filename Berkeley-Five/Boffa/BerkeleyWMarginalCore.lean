import Boffa.BerkeleyWMarginalData

/-! The tensor step on function vectors. We adjoin the least coordinate, hence
the new copy of the original ultrafilter is the outermost quantifier. -/
namespace Berkeley.WMarginal

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalFreeUltrafilter InternalFunctionUpdates
  InternalFunctionRestrictions InternalRelationOperations InternalHistoryInvariant
  InternalFiniteSets InternalWellOrders InternalInfiniteCardinals Tensor

universe u
variable {M : Type u} {E : M → M → Prop}

variable (hz : ZFModel E) {a b r s κ D K L U V W X Y i x y : M}

def Vectors (E : M → M → Prop) (a κ K : M) : Prop :=
  ∀ x, E x K ↔ IsFunction E x a κ

def vectorsAt {n} (a κ K : Fin n) : Formula n :=
  .all (.iff (.member 0 K.succ) (functionFormula.rename (ternaryVars 0 a.succ κ.succ)))

theorem vectors_spec {n} (a κ K : Fin n) (p : Fin n → M) :
    Realize E (vectorsAt a κ K) p ↔ Vectors E (p a) (p κ) (p K) := by
  simp only [vectorsAt, Vectors, Realize, realize_iff, realize_rename, realize_functionFormula]
  rfl

include hz in
theorem exists_vectors (a κ : M) : ∃ K, Vectors E a κ K := by
  obtain ⟨K,h⟩ := hz.separation 2 functionFormula (params2 a κ) (power hz (product hz a κ))
  refine ⟨K, fun x => ?_⟩
  rw [h x, mem_power hz, realize_functionFormula]
  exact ⟨And.right, fun f => ⟨(relation_iff_subset_product hz _ _ _).mp f.1.1,f⟩⟩

noncomputable def vectors (hz : ZFModel E) (a κ : M) : M :=
  Classical.choose (exists_vectors hz a κ)

theorem mem_vectors (x a κ : M) : E x (vectors hz a κ) ↔ IsFunction E x a κ :=
  Classical.choose_spec (exists_vectors hz a κ) x

theorem vectors_eq (h : Vectors E a κ K) : K = vectors hz a κ :=
  hz.extensionality _ _ fun x => (h x).trans (mem_vectors hz x a κ).symm

def Cut (E : M → M → Prop) (a i b : M) : Prop :=
  E i a ∧ ∀ j, E j b ↔ E j a ∧ j ≠ i

def cutAt {n} (a i b : Fin n) : Formula n :=
  .and (.member i a) (.all (.iff (.member 0 b.succ)
    (.and (.member 0 a.succ) (.neg (.equal 0 i.succ)))))

theorem cut_spec {n} (a i b : Fin n) (p : Fin n → M) :
    Realize E (cutAt a i b) p ↔ Cut E (p a) (p i) (p b) := by
  simp only [cutAt,Cut,realize_and,Realize,realize_iff,realize_neg]
  rfl

include hz in
theorem exists_cut (h : E i a) : ∃ b, Cut E a i b := by
  obtain ⟨b,hb⟩ := hz.separation 1 (.neg (.equal 0 1)) (fun _ => i) a
  exact ⟨b,h,fun j => by rw [hb,realize_neg]; rfl⟩

theorem Cut.sub (h : Cut E a i b) : Subset E b a := fun j hj => ((h.2 j).mp hj).1
theorem Cut.out (h : Cut E a i b) : ¬ E i b := fun hi => ((h.2 i).mp hi).2 rfl

theorem cut_eq (h : Cut E a i b) : a = insert hz i b := by
  apply hz.extensionality
  intro j
  rw [mem_insert hz, h.2]
  by_cases hj : j = i
  · subst j
    exact ⟨fun _ => Or.inl rfl, fun _ => h.1⟩
  exact ⟨fun he => Or.inr ⟨he,hj⟩, fun he => (he.resolve_left hj).1⟩

theorem cut_update (hc : Cut E a i b) (hy : IsFunction E y b κ) (hx : E x κ) :
    IsFunction E (update hz y i x) a κ := by
  refine ⟨partialFunction_update hz (partialFunction_mono hy.1 hc.sub (fun _ h => h))
    hc.1 hx (fun ⟨_,he⟩ => hc.out (rel_typed hz hy.1.1 he).1), ?_⟩
  intro j hj
  by_cases he : j = i
  · exact ⟨x,(rel_update hz _ _ _ _ _).mpr (Or.inr ⟨he,rfl⟩)⟩
  obtain ⟨z,hz'⟩ := hy.2 _ ((hc.2 j).mpr ⟨hj,he⟩)
  exact ⟨z,(rel_update hz _ _ _ _ _).mpr (Or.inl hz')⟩

def updatedAt {n} (z y i x : Fin n) : Formula n :=
  .all (.iff (.member 0 z.succ) (.or (.member 0 y.succ) (orderedPairAt 0 i.succ x.succ)))

theorem updated_spec {n} (z y i x : Fin n) (p : Fin n → M) :
    Realize E (updatedAt z y i x) p ↔ p z = update hz (p y) (p i) (p x) := by
  simp only [updatedAt, Realize, realize_iff, realize_or, realize_orderedPairAt,
    isOrderedPair_iff hz]
  exact ⟨fun h => hz.extensionality _ _ fun w => (h w).trans (mem_update hz _ _ _ _).symm,
    fun h w => by change E w (p z) ↔ _; rw [h]; exact mem_update hz _ _ _ _⟩

def hitAt {n} (X y i x : Fin n) : Formula n :=
  .exists_ (.and (updatedAt 0 y.succ i.succ x.succ) (.member 0 X.succ))

theorem hit_spec {n} (X y i x : Fin n) (p : Fin n → M) :
    Realize E (hitAt X y i x) p ↔ E (update hz (p y) (p i) (p x)) (p X) := by
  simp only [hitAt,realize_exists,realize_and,updated_spec hz,Realize]
  change (∃ z, z = update hz (p y) (p i) (p x) ∧ E z (p X)) ↔ _
  rw [exists_eq_left]

def Nested (hz : ZFModel E) (X i U V : M) : Prop :=
  ∃ A, E A U ∧ ∀ x, E x A → ∃ B, E B V ∧ ∀ y, E y B → E (update hz y i x) X

def nestedFormula : Formula 4 :=
  .exists_ (.and (.member 0 3) (.all (.implies (.member 0 1)
    (.exists_ (.and (.member 0 6) (.all (.implies (.member 0 1) (hitAt 4 0 5 2))))))))

theorem nested_spec (p : Fin 4 → M) :
    Realize E nestedFormula p ↔ Nested hz (p 0) (p 1) (p 2) (p 3) := by
  simp only [nestedFormula, Nested, realize_exists,realize_and,Realize,hit_spec hz]
  rfl

def Push (hz : ZFModel E) (K i U V W : M) : Prop :=
  ∀ X, E X W ↔ Subset E X K ∧ Nested hz X i U V

def pushAt {n} (K i U V W : Fin n) : Formula n :=
  .all (.iff (.member 0 W.succ) (.and (subsetAt 0 K.succ)
    (nestedFormula.rename (fourVars 0 i.succ U.succ V.succ))))

theorem push_spec {n} (K i U V W : Fin n) (p : Fin n → M) :
    Realize E (pushAt K i U V W) p ↔ Push hz (p K) (p i) (p U) (p V) (p W) := by
  simp only [pushAt,Push,Realize,realize_iff,realize_and,realize_subsetAt,realize_rename,nested_spec hz]
  rfl

theorem exists_push (K i U V : M) : ∃ W, Push hz K i U V W := by
  obtain ⟨W,h⟩ := hz.separation 3 nestedFormula (extend i (params2 U V)) (power hz K)
  exact ⟨W,fun X => by rw [h X, mem_power hz, nested_spec hz]; rfl⟩


theorem proper_push (hc : Cut E a i b)
    (hu : Proper E κ (fun x => E x U)) (hv : Proper E (vectors hz b κ) (fun x => E x V))
    (hw : Push hz (vectors hz a κ) i U V W) :
    Proper E (vectors hz a κ) (fun x => E x W) := by
  refine ⟨fun X h => ((hw X).mp h).1, ?_, ?_, ?_, ?_⟩
  · exact (hw _).mpr ⟨fun _ h => h, κ, hu.whole, fun x hx => ⟨_,hv.whole, fun y hy =>
      (mem_vectors hz _ _ _).mpr (cut_update hz hc ((mem_vectors hz _ _ _).mp hy) hx)⟩⟩
  · intro X h
    obtain ⟨_,A,hA,t⟩ := (hw _).mp h
    obtain ⟨x,hx⟩ := hu.nonempty _ hA
    obtain ⟨B,hB,l⟩ := t x hx
    obtain ⟨y,hy⟩ := hv.nonempty _ hB
    exact ⟨_,l _ hy⟩
  · intro X Y h hXY hY
    obtain ⟨_,A,hA,t⟩ := (hw _).mp h
    refine (hw _).mpr ⟨hY,A,hA,?_⟩
    intro x hx
    obtain ⟨B,hB,l⟩ := t x hx
    exact ⟨B,hB,fun y hy => hXY _ (l y hy)⟩
  · intro X Y h k
    obtain ⟨hx,A,hA,t⟩ := (hw _).mp h
    obtain ⟨_,A',hA',t'⟩ := (hw _).mp k
    obtain ⟨C,hC,u,u'⟩ := hu.refineBoth _ _ hA hA'
    obtain ⟨I,hI⟩ := exists_meet hz X Y
    have isx : Subset E I X := fun _ hi => ((hI _).mp hi).1
    refine ⟨I,(hw _).mpr ⟨fun _ hi => hx _ (isx _ hi),C,hC,?_⟩,
      isx,fun _ hi => ((hI _).mp hi).2⟩
    intro x he
    obtain ⟨B,hB,l⟩ := t _ (u _ he)
    obtain ⟨B',hB',l'⟩ := t' _ (u' _ he)
    obtain ⟨F,hF,v,v'⟩ := hv.refineBoth _ _ hB hB'
    exact ⟨F,hF,fun y hy => (hI _).mpr ⟨l _ (v _ hy),l' _ (v' _ hy)⟩⟩

private def evalFormula : Formula 4 :=
  .exists_ (.exists_ (.exists_ (.and (orderedPairAt 3 2 1)
    (.and (updatedAt 0 1 5 2) (relAt 6 0 4)))))

private theorem eval_spec (p : Fin 4 → M) :
    Realize E evalFormula p ↔
      ∃ x y z, p 0 = orderedPair hz x y ∧ z = update hz y (p 2) x ∧ Rel E (p 3) z (p 1) := by
  simp only [evalFormula,realize_exists,realize_and,realize_orderedPairAt,isOrderedPair_iff hz,
    updated_spec hz,realize_relAt]
  rfl

theorem good_push (hc : Cut E a i b)
    (hu : Good hz D κ U) (hv : Good hz D (vectors hz b κ) V)
    (hw : Push hz (vectors hz a κ) i U V W) : Good hz D (vectors hz a κ) W := by
  refine ⟨proper_push hz hc hu.proper hv.proper hw, ?_⟩
  intro f hf
  let L := vectors hz b κ
  let K := vectors hz a κ
  let g := graph hz evalFormula (params2 i f) (product hz κ L) (power hz D)
  have hg : IsFunction E g (product hz κ L) (power hz D) := by
    apply graph_function hz
    · intro p c d _ _ _ h h'
      obtain ⟨x,y,z,hp,hz',hc⟩ := (eval_spec hz _).mp h
      obtain ⟨x',y',z',hp',hz'',hd⟩ := (eval_spec hz _).mp h'
      obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp (hp.symm.trans hp')
      have he : z = z' := hz'.trans hz''.symm
      rw [← he] at hd
      exact hf.1.2 _ _ _ hc hd
    · intro p hp
      obtain ⟨x,hx,y,hy,rfl⟩ := (mem_product hz _ _ _).mp hp
      have hk : E (update hz y i x) K :=
        (mem_vectors hz _ _ _).mpr (cut_update hz hc ((mem_vectors hz _ _ _).mp hy) hx)
      obtain ⟨c,hc⟩ := hf.2 _ hk
      exact ⟨c,(rel_typed hz hf.1.1 hc).2,(eval_spec hz _).mpr ⟨x,y,_,rfl,rfl,hc⟩⟩
  obtain ⟨T,hT⟩ := exists_tensor hz κ L U V
  obtain ⟨c,R,hc',hR,hcol⟩ := (good_tensor hz hu hv hT).homogeneous _ hg
  obtain ⟨_,A,hA,t⟩ := (hT R).mp hR
  obtain ⟨X,hX⟩ := hz.separation 2 (relAt 1 0 2) (params2 f c) K
  have hs (x : M) : E x X ↔ E x K ∧ Rel E f x c := by rw [hX x,realize_relAt]; rfl
  refine ⟨c,X,hc',(hw _).mpr ⟨fun _ h => ((hs _).mp h).1,A,hA,?_⟩,
    fun _ h => ((hs _).mp h).2⟩
  intro x hx
  obtain ⟨B,hB,k⟩ := t _ hx
  refine ⟨B,hB,?_⟩
  intro y hy
  have h := hcol _ ((rel_iff_mem_orderedPair hz _ _ _).mp (k y hy))
  obtain ⟨_,_,he⟩ := (rel_graph hz _ _ _ _ _ _).mp h
  obtain ⟨p,q,z,hp,hz',hfc⟩ := (eval_spec hz _).mp he
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp hp
  change z = update hz y i x at hz'
  subst z
  exact (hs _).mpr ⟨(rel_typed hz hf.1.1 hfc).1,hfc⟩

theorem vectors_empty (κ : M) : vectors hz (empty hz) κ = singleton hz (empty hz) := by
  apply hz.extensionality
  intro x
  rw [mem_vectors hz,mem_singleton hz]
  refine ⟨fun h => empty_unique hz (fun z hz' => ?_),fun h => h.symm ▸ isFunction_empty hz κ⟩
  obtain ⟨i,hi,_⟩ := h.1.1 z hz'
  exact mem_empty hz _ hi

theorem good_empty (D κ : M) :
    Good hz D (vectors hz (empty hz) κ) (singleton hz (vectors hz (empty hz) κ)) := by
  rw [vectors_empty hz]
  let z := empty hz
  let K := singleton hz z
  have hK : E z K := (mem_singleton hz _ _).mpr rfl
  have hU : E K (singleton hz K) := (mem_singleton hz _ _).mpr rfl
  refine ⟨⟨?_,hU,?_,?_,?_⟩,?_⟩
  · intro X hX
    rw [(mem_singleton hz _ _).mp hX]
    exact fun _ h => h
  · intro X hX
    rw [(mem_singleton hz _ _).mp hX]
    exact ⟨z,hK⟩
  · intro X Y hX hXY hY
    rw [(mem_singleton hz _ _).mp hX] at hXY
    exact (mem_singleton hz _ _).mpr (hz.extensionality _ _ fun x => ⟨hY x,hXY x⟩)
  · intro X Y hX hY
    rw [(mem_singleton hz _ _).mp hX,(mem_singleton hz _ _).mp hY]
    exact ⟨K,hU,fun _ h => h,fun _ h => h⟩
  · intro f hf
    obtain ⟨c,hc⟩ := hf.2 _ hK
    exact ⟨c,K,(rel_typed hz hf.1.1 hc).2,hU,fun x hx =>
      ((mem_singleton hz _ _).mp hx).symm ▸ hc⟩

end Berkeley.WMarginal
