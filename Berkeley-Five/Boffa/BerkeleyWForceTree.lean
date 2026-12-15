import Boffa.BerkeleyWForcePoset
/-! Images and pullbacks of internal large trees. No simultaneous choices of
lifts of their nodes are made, even at a nonstandard level. -/
namespace Berkeley.WForce

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalFreeUltrafilter
  InternalOrdinals InternalFunctionUpdates InternalFunctionRestrictions InternalHistoryInvariant
  InternalRelationOperations GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}

variable (hz : ZFModel E) {K L U V f s t u T S R x y z n m : M}

include hz in
theorem seq_append (ht : IsFiniteSequence E t K) (hx : E x K) :
    ∃ u, IsFiniteSequence E u K ∧ Append E t x u := by
  obtain ⟨n,hn,ht⟩ := ht
  exact ⟨_,⟨_,(mem_omega hz _).mp (succ_mem_omega hz ((mem_omega hz _).mpr hn)),
    function_update_on_succ hz ht hx⟩,(append_iff_update hz (function_domain hz ht)).mpr rfl⟩

theorem Diagram.nonempty_tree {hz : ZFModel E} (d : Diagram hz) {a : M} (ha : E a d.O) :
    ∃ t T, d.Tree a t T := by
  refine ⟨empty hz,finiteSequences hz (d.K a),fun _ h => h,
    (mem_finiteSequences hz _ _).mpr (InternalFiniteRangeUnion.finiteSequence_empty hz _),
    fun _ _ hx _ _ => hx,fun _ _ => Or.inr (fun _ h => (mem_empty hz _ h).elim),?_⟩
  intro s hs _
  refine ⟨_,(d.proper _ ha).whole,?_⟩
  intro x
  refine ⟨fun hx => ⟨hx,?_⟩,And.left⟩
  obtain ⟨u,hu,ha⟩ := seq_append hz ((mem_finiteSequences hz _ _).mp hs) hx
  exact ⟨u,(mem_finiteSequences hz _ _).mpr hu,ha⟩

include hz in
theorem SeqMap.append (h : SeqMap E f t s) (hxy : Rel E f x y)
    {v : M} (htu : Append E t x u) (hsv : Append E s y v) : SeqMap E f u v := by
  obtain ⟨n,ht,hs,h⟩ := h
  rw [(append_iff_update hz ht).mp htu,(append_iff_update hz hs).mp hsv]
  refine ⟨_,isDomain_update hz ht n x,isDomain_update hz hs n y,?_⟩
  intro i a b ha hb
  rcases (rel_update hz _ _ _ _ _).mp ha with ha | ⟨rfl,rfl⟩ <;>
    rcases (rel_update hz _ _ _ _ _).mp hb with hb | ⟨he,heb⟩
  · exact h i a b ha hb
  · subst i
    exact (not_mem_self hz _ ((ht _).mpr ⟨_,ha⟩)).elim
  · exact (not_mem_self hz _ ((hs _).mpr ⟨_,hb⟩)).elim
  · exact heb.symm ▸ hxy

theorem domain_mono (ht : IsDomain E n t) (hs : IsDomain E m s) (hts : Subset E t s) :
    Subset E n m := by
  intro i hi
  obtain ⟨x,hx⟩ := (ht i).mp hi
  exact (hs i).mpr ⟨x,rel_mono hts hx⟩

include hz in
theorem SeqMap.reflect (hf : IsFiniteSequence E t K) (hs : IsFiniteSequence E s K)
    (ht : SeqMap E f t x) (hu : SeqMap E f s y) (hxy : Subset E x y)
    (h : Comparable E s t) : Subset E t s := by
  rcases h with h|h
  · obtain ⟨m,_,hm⟩ := hs
    obtain ⟨n,_,hn⟩ := hf
    have hnm := domain_mono (ht.right_dom hz (function_domain hz hn))
      (hu.right_dom hz (function_domain hz hm)) hxy
    have he := restrict_eq_of_extension hz hm hn.1 h
    rw [← he]
    intro p hp
    obtain ⟨i,hi,x,_,hx⟩ := hn.1.1 p hp
    rw [(isOrderedPair_iff hz _ _ _).mp hx]
    exact (rel_iff_mem_orderedPair hz _ _ _).mp
      ((rel_restrict hz _ _ _ _).mpr ⟨⟨p,hx,hp⟩,hnm _ hi⟩)
  · exact h

include hz in
theorem SeqMap.prefix (ht : IsFiniteSequence E t K) (_hs : IsFiniteSequence E s L)
    (h : SeqMap E f t s) (hu : IsFiniteSequence E u L) (hus : Subset E u s) :
    ∃ v, IsFiniteSequence E v K ∧ Subset E v t ∧ SeqMap E f v u := by
  obtain ⟨n,_,ht⟩ := ht
  obtain ⟨m,hm,hu⟩ := hu
  have hmn := domain_mono (function_domain hz hu) (h.right_dom hz (function_domain hz ht)) hus
  have hv := restrict_function hz ht hmn
  exact ⟨_,⟨m,hm,hv⟩,restrict_subset hz t m,m,function_domain hz hv,function_domain hz hu,
    fun _ _ _ hx hy => h.entry (rel_mono (restrict_subset hz t m) hx) (rel_mono hus hy)⟩

include hz in
private theorem pull_set (K f B : M) :
    ∃ A, ∀ x, E x A ↔ E x K ∧ ∃ y, Rel E f x y ∧ E y B := by
  obtain ⟨A,hA⟩ := hz.separation 2 (.exists_ (.and (relAt 2 1 0) (.member 0 3))) (params2 f B) K
  refine ⟨A,?_⟩
  intro x
  rw [hA x]
  simp only [realize_exists,realize_and,realize_relAt,Realize]
  rfl

theorem map_image (hU : Proper E K (fun x => E x U)) (hf : Map E K U L V f)
    (hT : IsTree E K U (finiteSequences hz K) t T) :
    ∃ s S, IsTree E L V (finiteSequences hz L) s S ∧ SeqMap E f t s ∧ ImageTree E f T S := by
  obtain ⟨s,hs,hm⟩ := seqMap_exists hz hf.fn (seq_of_mem hz hT hT.stem)
  obtain ⟨S,hS⟩ := hz.separation 2 (.exists_ (.and (.member 0 2) (seqMapAt 3 0 1)))
    (params2 T f) (finiteSequences hz L)
  have spec (y : M) : E y S ↔ IsFiniteSequence E y L ∧ ∃ x, E x T ∧ SeqMap E f x y := by
    rw [hS y,mem_finiteSequences hz]
    simp only [realize_exists,realize_and,Realize,realize_seqMapAt]
    rfl
  have fw (x : M) (hx : E x T) : ∃ y, E y S ∧ SeqMap E f x y := by
    obtain ⟨y,hy,h⟩ := seqMap_exists hz hf.fn (seq_of_mem hz hT hx)
    exact ⟨y,(spec y).mpr ⟨hy,x,hx,h⟩,h⟩
  refine ⟨s,S,⟨fun y hy => ((hS y).mp hy).1,(spec s).mpr ⟨hs,t,hT.stem,hm⟩,?_,?_,?_⟩,
    hm,fw,fun y hy => ((spec y).mp hy).2⟩
  · intro u y hu hy huy
    obtain ⟨hyl,x,hx,h⟩ := (spec y).mp hy
    have hu' := (mem_finiteSequences hz _ _).mp hu
    obtain ⟨v,hv,hvx,hvu⟩ := h.prefix hz (seq_of_mem hz hT hx) hyl hu' huy
    exact (spec u).mpr ⟨hu',v,hT.initialSegments v x ((mem_finiteSequences hz _ _).mpr hv) hx hvx,hvu⟩
  · intro y hy
    obtain ⟨hyl,x,hx,h⟩ := (spec y).mp hy
    exact (hT.comparable _ hx).imp (h.mono hz hf.fn hm hyl) (hm.mono hz hf.fn h hs)
  · intro y hy hsy
    obtain ⟨hyl,x,hx,h⟩ := (spec y).mp hy
    have htx := hm.reflect hz (seq_of_mem hz hT hT.stem) (seq_of_mem hz hT hx) h hsy
      (hT.comparable _ hx)
    obtain ⟨A,hA,hAx⟩ := hT.splits x hx htx
    obtain ⟨B,hB⟩ := exists_successor_set hz L S y
    obtain ⟨C,hC⟩ := pull_set hz K f B
    refine ⟨B,(hf.marginal C B (fun z hz' => ((hB z).mp hz').1) hC).mp ?_,hB⟩
    have hCA : Subset E A C := by
      intro a ha
      obtain ⟨hak,v,hv,hxv⟩ := (hAx a).mp ha
      obtain ⟨b,hb⟩ := hf.fn.2 a hak
      have hbl := (rel_typed hz hf.fn.1.1 hb).2
      obtain ⟨u,hu,hyu⟩ := seq_append hz hyl hbl
      exact (hC a).mpr ⟨hak,b,hb,(hB b).mpr ⟨hbl,u,(spec u).mpr
        ⟨hu,v,hv,h.append hz hb hxv hyu⟩,hyu⟩⟩
    exact (hU.upward A C hA hCA
      (fun a ha => ((hC a).mp ha).1))

theorem ImageTree.unique (hf : IsFunction E f K L)
    (hu : IsTree E L V (finiteSequences hz L) s S)
    (hv : IsTree E L V (finiteSequences hz L) u R)
    (hi : ImageTree E f T S) (hi' : ImageTree E f T R) : S = R := by
  apply hz.extensionality
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := hi.2 _ hy
    obtain ⟨z,hz',hxz⟩ := hi'.1 _ hx
    exact hxz.unique hz hf hxy (seq_of_mem hz hv hz') (seq_of_mem hz hu hy) ▸ hz'
  · intro hy
    obtain ⟨x,hx,hxy⟩ := hi'.2 _ hy
    obtain ⟨z,hz',hxz⟩ := hi.1 _ hx
    exact hxz.unique hz hf hxy (seq_of_mem hz hu hz') (seq_of_mem hz hv hy) ▸ hz'


/- Commuting maps on vector carriers induce commuting projections of stems. -/
include hz in
theorem SeqMap.square {g h i v : M} (ht : SeqMap E f t u)
    (hs : SeqMap E g s v) (hm : SeqMap E h t s)
    (hc : ∀ x y z w, Rel E h x y → Rel E f x z → Rel E g y w → Rel E i z w) :
    SeqMap E i u v := by
  obtain ⟨n,ha,hb,he⟩ := hm
  refine ⟨n,ht.right_dom hz ha,hs.right_dom hz hb,?_⟩
  intro j z w hz' hw
  obtain ⟨x,hx,hxz⟩ := ht.backward hz'
  obtain ⟨y,hy,hyw⟩ := hs.backward hw
  exact hc x y z w (he _ _ _ hx hy) hxz hyw

theorem Diagram.ext_map {hz : ZFModel E} (d : Diagram hz)
    {a t T b s S a' t' T' b' s' S' f g : M} (hab' : d.sub a' b')
    (hS' : d.Tree b' s' S') (h : d.Ext a t T b s S)
    (ht : SeqMap E f t t') (hT : ImageTree E f T T')
    (hs : SeqMap E g s s') (hS : ImageTree E g S S')
    (hg : IsFunction E g (d.K b) (d.K b'))
    (hcommute : ∀ x y z w, Rel E (d.f a b) x y → Rel E f x z → Rel E g y w →
      Rel E (d.f a' b') z w) : d.Ext a' t' T' b' s' S' := by
  obtain ⟨_,⟨u,hu,htu,hsu⟩,hTS⟩ := h
  obtain ⟨v,hv,huv⟩ := hS.1 _ hu
  refine ⟨hab',⟨v,hv,ht.square hz huv htu hcommute,
    hs.mono hz hg huv (seq_of_mem hz hS' hS'.stem) hsu⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,hyx⟩ := hT.2 _ hx
  obtain ⟨z,hz',hyz⟩ := hTS _ hy
  obtain ⟨w,hw,hzw⟩ := hS.1 _ hz'
  exact ⟨w,hw,hyx.square hz hzw hyz hcommute⟩

/-- Pull a tree back to the larger vector alphabet, choosing the stem upstairs.
Only the prefix-comparable nodes in the inverse image are used. -/
theorem pull_tree (hU : Proper E K (fun x => E x U)) (hf : Map E K U L V f)
    (hS : IsTree E L V (finiteSequences hz L) s S) (ht : IsFiniteSequence E t K)
    (hm : SeqMap E f t s) :
    ∃ T, IsTree E K U (finiteSequences hz K) t T ∧
      ∀ x, E x T → ∃ y, E y S ∧ SeqMap E f x y := by
  let φ : Formula 4 := .and (comparableAt 0 1)
    (.exists_ (.and (.member 0 3) (seqMapAt 4 1 0)))
  obtain ⟨T,hT⟩ := hz.separation 3 φ (extend t (params2 S f)) (finiteSequences hz K)
  have spec (x : M) : E x T ↔ IsFiniteSequence E x K ∧ Comparable E x t ∧
      ∃ y, E y S ∧ SeqMap E f x y := by
    rw [hT x,mem_finiteSequences hz]
    simp only [φ,realize_and,realize_comparableAt,realize_exists,Realize,realize_seqMapAt]
    rfl
  refine ⟨T,⟨fun x hx => ((hT x).mp hx).1,(spec t).mpr
    ⟨ht,Or.inl (fun _ h => h),s,hS.stem,hm⟩,?_,fun x hx => ((spec x).mp hx).2.1,?_⟩,
    fun x hx => ((spec x).mp hx).2.2⟩
  · intro u x hu hx hux
    obtain ⟨hxk,hxt,y,hy,hxy⟩ := (spec x).mp hx
    have hu' := (mem_finiteSequences hz _ _).mp hu
    obtain ⟨v,hv,huv⟩ := seqMap_exists hz hf.fn hu'
    refine (spec u).mpr ⟨hu',?_,v,hS.initialSegments v y ((mem_finiteSequences hz _ _).mpr hv)
      hy (huv.mono hz hf.fn hxy hv hux),huv⟩
    rcases hxt with h|h
    · exact Or.inl (fun i hi => h i (hux i hi))
    · exact prefixes_comparable hz hu' ht hxk hux h
  · intro x hx htx
    obtain ⟨hxk,_,y,hy,hxy⟩ := (spec x).mp hx
    have hyl := seq_of_mem hz hS hy
    obtain ⟨B,hB,hBy⟩ := hS.splits y hy (hm.mono hz hf.fn hxy (seq_of_mem hz hS hS.stem) htx)
    obtain ⟨A,hA⟩ := pull_set hz K f B
    have hAU := (hf.marginal _ _ (fun b hb => ((hBy b).mp hb).1) hA).mpr hB
    obtain ⟨C,hC⟩ := exists_successor_set hz K T x
    refine ⟨C,hU.upward A C hAU ?_ (fun z hz' => ((hC z).mp hz').1),hC⟩
    intro a ha
    obtain ⟨hak,b,hab,hb⟩ := (hA a).mp ha
    obtain ⟨_,v,hv,hyv⟩ := (hBy b).mp hb
    obtain ⟨u,hu,hxu⟩ := seq_append hz hxk hak
    have htu : Subset E t u := fun i hi => (hxu.choose_spec.2 i).mpr (Or.inl (htx i hi))
    exact (hC a).mpr ⟨hak,u,(spec u).mpr
      ⟨hu,Or.inr htu,v,hv,hxy.append hz hab hxu hyv⟩,hxu⟩

theorem intersect_tree (hU : Proper E K (fun x => E x U))
    (hT : IsTree E K U (finiteSequences hz K) t T)
    (hR : IsTree E K U (finiteSequences hz K) t R) :
    ∃ A, IsTree E K U (finiteSequences hz K) t A ∧ Subset E A T ∧ Subset E A R := by
  obtain ⟨A,hA⟩ := hz.separation 1 (.member 0 1) (extend R Fin.elim0) T
  have hm (x : M) : E x A ↔ E x T ∧ E x R := hA x
  exact ⟨A,tree_intersection hz hU hT hR hm (fun _ h => (mem_finiteSequences hz _ _).mp h),
    fun x hx => ((hm x).mp hx).1,fun x hx => ((hm x).mp hx).2⟩

end Berkeley.WForce
