import Boffa.BerkeleyWGroupMove

/-! Transport of ordered supports and their associated measures under a
ground permutation. The inverse embedding witnesses the marginal law. -/
namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalRelationOperations InternalWellOrdering InternalFiniteSets
  InternalFunctionRestrictions WForce WMarginal WMarginal.Orders

universe u
variable {M : Type u} {E : M → M → Prop} {hz : ZFModel E}
  {J C X r Y s a b c f x y z κ : M} {d : Diagram hz}

theorem rename_pair : Rename hz C (orderedPair hz X r) (orderedPair hz Y s) ↔
    Renames E C X r Y s := by
  refine ⟨?_,fun h => ⟨_,_,_,_,rfl,rfl,h⟩⟩
  rintro ⟨U,p,V,q,hu,hv,h⟩
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp hu
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp hv
  exact h

theorem Rename.inv (h : Rename hz C a b) (hc : IsBijection E C J J) :
    Rename hz (inverse hz C J J) b a := by
  obtain ⟨X,r,Y,s,rfl,rfl,h⟩ := h
  have sp := rel_inverse hz hc.1.1.1.1
  exact rename_pair.mpr ⟨fun i j ij => (h.1 _ _ ((sp _ _).mp ij)).symm,
    fun i j k l ij kl => (h.2 _ _ _ _ ((sp _ _).mp ij) ((sp _ _).mp kl)).symm⟩

theorem Rename.comp {D : M} (h : Rename hz C a b) (k : Rename hz D b c) :
    Rename hz (compose hz C D J J) a c := by
  obtain ⟨X,r,Y,s,rfl,rfl,h⟩ := h
  obtain ⟨Y',s',Z,t,e,rfl,k⟩ := k
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp e
  have sp := rel_compose_raw hz C D J J
  apply rename_pair.mpr
  constructor
  · intro i j ij
    obtain ⟨_,_,u,iu,uj⟩ := (sp _ _).mp ij
    exact (h.1 _ _ iu).trans (k.1 _ _ uj)
  · intro i j v w ij vw
    obtain ⟨_,_,u,iu,uj⟩ := (sp _ _).mp ij
    obtain ⟨_,_,l,vl,lw⟩ := (sp _ _).mp vw
    exact (h.2 _ _ _ _ iu vl).trans (k.2 _ _ _ _ uj lw)

theorem Rename.dom (o : Orders hz J d) (ha : E a d.O) (hb : E b d.O)
    (h : Rename hz C a b) {i j : M} (ij : Rel E C i j) :
    E i (d.Dom a) ↔ E j (d.Dom b) := by
  obtain ⟨X,r,rfl,hX⟩ := (o.code _).mp ha
  obtain ⟨Y,s,rfl,hY⟩ := (o.code _).mp hb
  rw [o.dom _ _ hX,o.dom _ _ hY]
  exact (rename_pair.mp h).1 _ _ ij

theorem Rename.unique (o : Orders hz J d) (hc : IsBijection E C J J) (ha : E a d.O)
    (hb : E b d.O) (hk : E c d.O) (h : Rename hz C a b) (k : Rename hz C a c) : b = c := by
  obtain ⟨X,r,rfl,hX⟩ := (o.code _).mp ha
  obtain ⟨Y,s,rfl,hY⟩ := (o.code _).mp hb
  obtain ⟨Z,t,rfl,hZ⟩ := (o.code _).mp hk
  have h := rename_pair.mp h
  have k := rename_pair.mp k
  apply (orderedPair_eq_iff hz _ _ _ _).mpr
  constructor
  · apply hz.extensionality
    intro i
    by_cases hi : E i J
    · obtain ⟨j,ji⟩ := hc.2 _ hi
      exact (h.1 _ _ ji).symm.trans (k.1 _ _ ji)
    · exact iff_of_false (mt (hY.1.2 _) hi) (mt (hZ.1.2 _) hi)
  · apply graph_ext hz hY.2.2.1 hZ.2.2.1
    intro i j
    by_cases hij : E i J ∧ E j J
    · obtain ⟨u,ui⟩ := hc.2 _ hij.1
      obtain ⟨v,vj⟩ := hc.2 _ hij.2
      exact (h.2 _ _ _ _ ui vj).symm.trans (k.2 _ _ _ _ ui vj)
    · refine iff_of_false (fun hr => hij ?_) (fun hr => hij ?_)
      · exact (rel_typed hz hY.2.2.1 hr).imp (hY.1.2 _) (hY.1.2 _)
      · exact (rel_typed hz hZ.2.2.1 hr).imp (hZ.1.2 _) (hZ.1.2 _)

theorem restrict_bij (hz : ZFModel E) (hc : IsBijection E C J J)
    (hx : Subset E X J) (hy : Subset E Y J) (he : ∀ i j, Rel E C i j → (E i X ↔ E j Y)) :
    IsBijection E (restrict hz C X) X Y := by
  have sp := rel_restrict hz C X
  have h := restrict_function hz hc.1.1 hx
  refine ⟨⟨⟨⟨?_,h.1.2⟩,h.2⟩,?_⟩,?_⟩
  · intro z hz'
    obtain ⟨i,hi,j,_,hij⟩ := h.1.1 z hz'
    have ij : Rel E C i j := ((sp i j).mp ⟨z,hij,hz'⟩).1
    exact ⟨i,hi,j,(he i j ij).mp hi,hij⟩
  · exact fun i j k h1 h2 => hc.1.2 _ _ _ ((sp _ _).mp h1).1 ((sp _ _).mp h2).1
  · intro j hj
    obtain ⟨i,hij⟩ := hc.2 _ (hy _ hj)
    exact ⟨i,(sp _ _).mpr ⟨hij,(he _ _ hij).mpr hj⟩⟩

theorem rename_exists (o : Orders hz J d) (hc : IsBijection E C J J) (ha : E a d.O) :
    ∃ b, E b d.O ∧ Rename hz C a b := by
  obtain ⟨X,r,rfl,hX⟩ := (o.code _).mp ha
  obtain ⟨Y,hY,sp⟩ := enumerated_image hz hX.1.1 hc.1.1.1
    (fun i hi => hc.1.1.2 i (hX.1.2 _ hi))
  have hy : Subset E Y J := by
    intro j hj
    obtain ⟨i,_,hij⟩ := (sp j).mp hj
    exact (rel_typed hz hc.1.1.1.1 hij).2
  have he (i j) (ij : Rel E C i j) : E i X ↔ E j Y := by
    refine ⟨fun hi => (sp j).mpr ⟨i,hi,ij⟩,fun hj => ?_⟩
    obtain ⟨k,hk,kj⟩ := (sp j).mp hj
    exact hc.1.2 k i j kj ij ▸ hk
  let F := restrict hz C X
  let s := InternalWellOrderImage.order hz r F Y
  have hf : IsBijection E F X Y := restrict_bij hz hc hX.1.2 hy he
  obtain ⟨i,hi⟩ := hX.2.1
  obtain ⟨j,hj⟩ := hf.1.1.2 _ hi
  have hv : Valid hz J Y s := ⟨⟨hY,hy⟩,⟨j,(rel_typed hz hf.1.1.1.1 hj).2⟩,
    graph_relation hz _ _ _ _,InternalWellOrderImage.wellOrder hz hX.2.2.2 hf.1.1.1 hf.2⟩
  refine ⟨_,(o.code _).mpr ⟨Y,s,rfl,hv⟩,rename_pair.mpr ⟨he,?_⟩⟩
  have least (i j) (hi : E i X) (ij : Rel E C i j) : InternalWellOrderImage.LeastPreimage E r F i j := by
    refine ⟨(rel_restrict hz _ _ _ _).mpr ⟨ij,hi⟩,fun k hk => ?_⟩
    have e := hc.1.2 k i j ((rel_restrict hz _ _ _ _).mp hk).1 ij
    exact e.symm ▸ hX.2.2.2.1 i hi
  intro i j k l ij kl
  rw [show s = InternalWellOrderImage.order hz r F Y from rfl,InternalWellOrderImage.rel_order]
  constructor
  · intro h
    obtain ⟨hi,hk⟩ := rel_typed hz hX.2.2.1 h
    exact ⟨(he _ _ ij).mp hi,(he _ _ kl).mp hk,_,_,least _ _ hi ij,least _ _ hk kl,h⟩
  · rintro ⟨_,_,u,v,hu,hv,h⟩
    have e1 := hc.1.2 u i j ((rel_restrict hz _ _ _ _).mp hu.1).1 ij
    have e2 := hc.1.2 v k l ((rel_restrict hz _ _ _ _).mp hv.1).1 kl
    exact e1 ▸ e2 ▸ h

theorem Row.unique (hz : ZFModel E) (hc : IsBijection E C J J) (hY : Subset E Y J)
    (hy : IsFunction E y Y κ) (hz' : IsFunction E z Y κ)
    (h : Row E C x y) (k : Row E C x z) : y = z := by
  apply graph_ext hz hy.1.1 hz'.1.1
  intro j u
  by_cases hj : E j Y
  · obtain ⟨i,ij⟩ := hc.2 j (hY _ hj)
    exact (h i j u ij).symm.trans (k i j u ij)
  · exact iff_of_false (fun h => hj (rel_typed hz hy.1.1 h).1)
      (fun h => hj (rel_typed hz hz'.1.1 h).1)

theorem row_exists (hz : ZFModel E) (hc : IsBijection E C J J)
    (hX : Subset E X J) (hY : Subset E Y J) (he : ∀ i j, Rel E C i j → (E i X ↔ E j Y))
    (hx : IsFunction E x X κ) : ∃ y, IsFunction E y Y κ ∧ Row E C x y := by
  have hf := restrict_bij hz hc hX hY he
  have hi := inverse_bijection hz hf
  refine ⟨_,function_compose hz hi.1.1 hx,?_⟩
  intro i j z ij
  rw [rel_compose hz hi.1.1.1.1 hx.1.1]
  constructor
  · exact fun h => ⟨i,(rel_inverse hz hf.1.1.1.1 _ _).mpr
      ((rel_restrict hz _ _ _ _).mpr ⟨ij,(rel_typed hz hx.1.1 h).1⟩),h⟩
  · rintro ⟨k,jk,h⟩
    have ki := ((rel_restrict hz _ _ _ _).mp ((rel_inverse hz hf.1.1.1.1 _ _).mp jk)).1
    exact hc.1.2 k i j ki ij ▸ h


theorem Row.inv (hz : ZFModel E) (h : Row E C x y) (hc : IsBijection E C J J) :
    Row E (inverse hz C J J) y x :=
  fun i j z ji => (h j i z ((rel_inverse hz hc.1.1.1.1 i j).mp ji)).symm

theorem Row.comp (hz : ZFModel E) {D : M} (h : Row E C x y) (k : Row E D y z) :
    Row E (compose hz C D J J) x z := by
  intro i j w ij
  obtain ⟨_,_,u,iu,uj⟩ := (rel_compose_raw hz _ _ _ _ _ _).mp ij
  exact (h _ _ _ iu).trans (k _ _ _ uj)

def rowAt {k} (C x y : Fin k) : Formula k :=
  .all (.all (.all (.implies (relAt C.succ.succ.succ 2 1)
    (.iff (relAt x.succ.succ.succ 2 0) (relAt y.succ.succ.succ 1 0)))))

theorem row_spec {k} (C x y : Fin k) (e : Fin k → M) :
    Realize E (rowAt C x y) e ↔ Row E (e C) (e x) (e y) := by
  simp only [rowAt,Realize,realize_relAt,realize_iff,Row]
  rfl

noncomputable def rowMap (d : Diagram hz) (C a b : M) :=
  graph hz (rowAt 2 0 1) (fun _ : Fin 1 => C) (d.K a) (d.K b)

theorem rowMap_spec (d : Diagram hz) (C a b x y : M) :
    Rel E (rowMap d C a b) x y ↔ E x (d.K a) ∧ E y (d.K b) ∧ Row E C x y := by
  rw [rowMap,rel_graph,row_spec]
  rfl

theorem rowMap_rows (d : Diagram hz) (C a b : M) : Rows E C (rowMap d C a b) :=
  fun _ _ h => ((rowMap_spec d _ _ _ _ _).mp h).2.2

theorem rowMap_map (o : Orders hz J d) (v : Properties hz κ d) (hc : IsBijection E C J J)
    (ha : E a d.O) (hb : E b d.O) (hr : Rename hz C a b) :
    Map E (d.K a) (d.U a) (d.K b) (d.U b) (rowMap d C a b) := by
  obtain ⟨X,r,rfl,hX⟩ := (o.code _).mp ha
  obtain ⟨Y,s,rfl,hY⟩ := (o.code _).mp hb
  let a := orderedPair hz X r
  let b := orderedPair hz Y s
  have va : ∀ x, E x (d.K a) ↔ IsFunction E x X κ := by
    intro x
    rw [v.vector _ ha,o.dom _ _ hX]
  have vb : ∀ y, E y (d.K b) ↔ IsFunction E y Y κ := by
    intro y
    rw [v.vector _ hb,o.dom _ _ hY]
  have he := rename_pair.mp hr
  have sp := rowMap_spec d C a b
  let f := inverse hz C J J
  have fi := rel_inverse hz hc.1.1.1.1
  have emb : WMarginal.Embedding E X r Y s f := by
    constructor
    · intro j hj
      obtain ⟨i,ij⟩ := hc.2 _ (hY.1.2 _ hj)
      exact ⟨i,(he.1 _ _ ij).mpr hj,(fi _ _).mpr ij⟩
    · intro i j u w _ _ _ _ iu jw
      have ui := (fi _ _).mp iu
      have wj := (fi _ _).mp jw
      refine ⟨⟨?_,?_⟩,(he.2 _ _ _ _ ui wj).symm⟩
      · rintro rfl
        exact hc.1.2 _ _ _ ui wj
      · rintro rfl
        exact hc.1.1.1.2 _ _ _ ui wj
  refine ⟨⟨⟨graph_relation hz _ _ _ _,?_⟩,?_⟩,?_,?_⟩
  · intro x y z hxy hxz
    obtain ⟨_,hy,h⟩ := (sp _ _).mp hxy
    obtain ⟨_,hz',k⟩ := (sp _ _).mp hxz
    exact Row.unique hz hc hY.1.2 ((vb _).mp hy) ((vb _).mp hz') h k
  · intro x hx
    obtain ⟨y,hy,h⟩ := row_exists hz hc hX.1.2 hY.1.2 he.1 ((va _).mp hx)
    exact ⟨y,(sp _ _).mpr ⟨hx,(vb _).mpr hy,h⟩⟩
  · intro y hy
    obtain ⟨x,hx,h⟩ := row_exists hz (inverse_bijection hz hc) hY.1.2 hX.1.2
      (fun i j ij => (he.1 _ _ ((fi _ _).mp ij)).symm) ((vb _).mp hy)
    exact ⟨x,(sp _ _).mpr ⟨(va _).mpr hx,hy,
      fun i j z ij => (h _ _ _ ((fi _ _).mpr ij)).symm⟩⟩
  · intro A B hB hA
    apply o.marginal _ _ _ _ f hX hY emb A B (fun x hx => ((hA x).mp hx).1) hB
    intro x y hx hy hm
    obtain ⟨y',hy',h⟩ := row_exists hz hc hX.1.2 hY.1.2 he.1 ((va _).mp hx)
    have ye : y' = y := by
      have fy := (vb _).mp hy
      apply graph_ext hz hy'.1.1 fy.1.1
      intro i z
      by_cases hi : E i Y
      · obtain ⟨j,hj,ij⟩ := emb.1 _ hi
        have ji := (fi _ _).mp ij
        constructor
        · exact fun u => hm _ _ _ hi hj ij ((h _ _ _ ji).mpr u)
        · intro u
          obtain ⟨w,hw⟩ := ((va _).mp hx).2 j hj
          have wz := fy.1.2 i w z (hm _ _ _ hi hj ij hw) u
          exact wz ▸ (h _ _ _ ji).mp hw
      · exact iff_of_false (fun t => hi (rel_typed hz hy'.1.1 t).1)
          (fun t => hi (rel_typed hz fy.1.1 t).1)
    subst y'
    refine ⟨fun hu => ?_,fun hu => (hA _).mpr ⟨hx,y,(sp _ _).mpr ⟨hx,hy,h⟩,hu⟩⟩
    obtain ⟨_,w,hw,hwB⟩ := (hA x).mp hu
    obtain ⟨_,hw,h'⟩ := (sp _ _).mp hw
    exact Row.unique hz hc hY.1.2 ((vb _).mp hw) hy' h' h ▸ hwB

theorem Rename.sub (o : Orders hz J d) (hc : IsBijection E C J J)
    {a' b' : M} (ha : E a d.O) (ha' : E a' d.O) (hb : E b d.O) (hb' : E b' d.O)
    (h : Rename hz C a a') (k : Rename hz C b b') (hab : d.sub a b) : d.sub a' b' := by
  obtain ⟨X,r,rfl,hX⟩ := (o.code _).mp ha
  obtain ⟨Y,s,rfl,hY⟩ := (o.code _).mp hb
  obtain ⟨U,t,rfl,hU⟩ := (o.code _).mp ha'
  obtain ⟨V,u,rfl,hV⟩ := (o.code _).mp hb'
  have h := rename_pair.mp h
  have k := rename_pair.mp k
  have e := (o.sub _ _ _ _ hX hY).mp hab
  apply (o.sub _ _ _ _ hU hV).mpr
  constructor
  · intro i hi
    obtain ⟨j,ji⟩ := hc.2 _ (hV.1.2 _ hi)
    exact (h.1 _ _ ji).mp (e.1 j ((k.1 _ _ ji).mpr hi))
  · intro i j hi hj
    obtain ⟨m,mi⟩ := hc.2 _ (hV.1.2 _ hi)
    obtain ⟨n,nj⟩ := hc.2 _ (hV.1.2 _ hj)
    exact (h.2 _ _ _ _ mi nj).symm.trans
      ((e.2 _ _ ((k.1 _ _ mi).mpr hi) ((k.1 _ _ nj).mpr hj)).trans (k.2 _ _ _ _ mi nj))

theorem dom_small (o : Orders hz J d) (ha : E a d.O) : WMarginal.Small hz J (d.Dom a) := by
  obtain ⟨X,r,rfl,hX⟩ := (o.code _).mp ha
  rw [o.dom _ _ hX]
  exact hX.1

theorem commute (o : Orders hz J d) (v : Properties hz κ d) (hc : IsBijection E C J J)
    {a' b' : M} (ha : E a d.O) (ha' : E a' d.O) (hb : E b d.O) (hb' : E b' d.O)
    (h : Rename hz C a a') (k : Rename hz C b b') (hab : d.sub a b)
    (x y z w : M) (xy : Rel E (d.f a b) x y) (xz : Rel E (rowMap d C a a') x z)
    (yw : Rel E (rowMap d C b b') y w) : Rel E (d.f a' b') z w := by
  obtain ⟨_,hz',rxz⟩ := (rowMap_spec _ _ _ _ _ _).mp xz
  obtain ⟨_,hw,ryw⟩ := (rowMap_spec _ _ _ _ _ _).mp yw
  obtain ⟨_,rfl⟩ := (v.proj _ _ ha hb hab _ _).mp xy
  have hab' := h.sub o hc ha ha' hb hb' k hab
  apply (v.proj _ _ ha' hb' hab' _ _).mpr
  refine ⟨hz',?_⟩
  have fr := restrict_function hz ((v.vector _ ha' _).mp hz') (o.dom_sub ha' hb' hab')
  refine Row.unique hz hc (dom_small o hb').2 ((v.vector _ hb' _).mp hw) fr ryw ?_
  intro i j u ij
  rw [rel_restrict,rel_restrict,rxz _ _ _ ij,k.dom o hb hb' ij]

end Berkeley.WGroup
