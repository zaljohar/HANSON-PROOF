import Boffa.BerkeleyWGroup

/-! Lemma 8. Lift a vertex automorphism while moving all unprotected
coordinates of a given finite set away from a second finite set. The
injection to fresh indices is constructed by internal induction in ω. -/
namespace Berkeley.WGroup

open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFiniteSets InternalOmega InternalOrdinals
  InternalDisplacement InternalWellOrdering InternalCardinals InternalInfiniteCardinals
  InternalFunctionUpdates InternalFunctionRestrictions InternalFiberSwap

variable {M : Type} {E : M → M → Prop} (hz : ZFModel E)

theorem outside_enum {A : M} (h : Enumerated E (omega hz) A) :
    ∃ y, E y (omega hz) ∧ ¬ E y A := by
  obtain ⟨n,f,hn,hf,hr⟩ := h
  have hi : Injects E A n := enumerated_injects hz (natural_isOrdinal hz hn) hf hr
  by_contra h'
  have hs : Subset E (succ hz n) A := by
    intro y hy
    exact Classical.byContradiction fun hno =>
      h' ⟨y,omega_transitive hz _ (succ_mem_omega hz hn) _ hy,hno⟩
  exact natural_no_successor_injection hz hn (injects_mono_domain hz hs hi)

theorem fresh_partners {S : M} (hs : Enumerated E (omega hz) S)
    (hsub : Subset E S (omega hz)) : ∃ H, Partners E (omega hz) H S := by
  obtain ⟨A,hA⟩ := hz.separation 1 (Formula.member 0 1).neg (fun _ => S) (omega hz)
  have spec (x : M) : E x A ↔ E x (omega hz) ∧ ¬ E x S := by
    rw [hA,realize_neg]
    rfl
  have fresh : ∀ n, E n (omega hz) → Injects E n A := by
    let v : Fin 1 → M := fun _ => A
    have zero : Realize E injectsFormula (extend (empty hz) v) :=
      (realize_injectsFormula E _).mpr ⟨_,isInjection_empty hz A⟩
    have step : ∀ n, E n (omega hz) → Realize E injectsFormula (extend n v) →
        Realize E injectsFormula (extend (succ hz n) v) := by
      intro n hn h
      have h' : Injects E n A := (realize_injectsFormula E _).mp h
      obtain ⟨f,hf⟩ := h'
      have hr : Enumerated E (omega hz) (range hz f A) :=
        ⟨n,f,hn,function_to_range hz hf.1,isRange_range hz hf.1.1.1⟩
      obtain ⟨y,hy,hy'⟩ := outside_enum hz (enumerated_union hz hs hr)
      have hys : ¬ E y S := fun he => hy' ((mem_binaryUnion hz _ _ _).mpr (Or.inl he))
      have hyr : ¬ E y (range hz f A) :=
        fun he => hy' ((mem_binaryUnion hz _ _ _).mpr (Or.inr he))
      have hu := injection_update hz (injection_to_range hz hf) (not_mem_self hz n) hyr
      exact (realize_injectsFormula E _).mpr ⟨update hz f n y,
        function_update_on_succ hz hf.1 ((spec y).mpr ⟨hy,hys⟩),hu.2⟩
    exact fun n hn => (realize_injectsFormula E _).mp (omega_induction hz _ v zero step n hn)
  obtain ⟨n,f,hn,hf,hr⟩ := hs
  obtain ⟨a,ha⟩ := enumerated_injects hz (natural_isOrdinal hz hn) hf hr
  obtain ⟨b,hb⟩ := fresh n hn
  have hi := injection_compose hz ha hb
  refine ⟨compose hz a b S A,hsub,hi.1.2,?_,hi.1.1.2,hi.2⟩
  intro i j hij
  obtain ⟨hsi,haj⟩ := rel_typed hz hi.1.1.1 hij
  exact ⟨hsi,(spec j).mp haj⟩

theorem indices {I a : M} (h : Small hz I a) :
    ∃ S, Enumerated E (omega hz) S ∧ Subset E S (omega hz) ∧
      ∀ x i, E (orderedPair hz x i) a → E i S := by
  let φ : Formula 2 := (orderedPairAt 1 0 2).exists_
  let f := graph hz φ Fin.elim0 a (omega hz)
  have spec (u i : M) : Realize E φ (extend u (extend i Fin.elim0)) ↔
      ∃ x, u = orderedPair hz x i := by
    simp only [φ,realize_exists,realize_orderedPairAt,isOrderedPair_iff hz]
    rfl
  have hf : IsFunction E f a (omega hz) := by
    apply graph_function hz
    · intro u i j _ _ _ hi hj
      obtain ⟨x,hx⟩ := (spec _ _).mp hi
      obtain ⟨y,hy⟩ := (spec _ _).mp hj
      exact ((orderedPair_eq_iff hz _ _ _ _).mp (hx.symm.trans hy)).2
    · intro u hu
      obtain ⟨x,_,i,hi,rfl⟩ := (mem_product hz _ _ _).mp (h.2 u hu)
      exact ⟨i,hi,(spec _ _).mpr ⟨x,rfl⟩⟩
  obtain ⟨S,hS,hS'⟩ := enumerated_image hz h.1 hf.1 hf.2
  refine ⟨S,hS,?_,?_⟩
  · intro i hi
    obtain ⟨_,_,he⟩ := (hS' i).mp hi
    exact (rel_typed hz hf.1.1 he).2
  · intro x i hx
    obtain ⟨y,_,j,hj,he⟩ := (mem_product hz _ _ _).mp (h.2 _ hx)
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp he
    exact (hS' i).mpr ⟨_,hx,(rel_graph hz _ _ _ _ _ _).mpr ⟨hx,hj,(spec _ _).mpr ⟨x,rfl⟩⟩⟩

/-- Read two coordinate pairs and apply the protected transposition in the
fiber over their source vertex. -/
def pairSwapFormula : Formula 5 :=
  ((orderedPairAt 4 3 1).and ((orderedPairAt 5 2 0).and
    ((relAt 6 3 2).and (swapAt 7 8 3 1 0)))).exists_.exists_.exists_.exists_

theorem pairSwap_spec (u v g H b : M) :
    Realize E pairSwapFormula (extend u (extend v (extend g (params2 H b)))) ↔
      ∃ x y i j, u = orderedPair hz x i ∧ v = orderedPair hz y j ∧
        Rel E g x y ∧ Swap E H b x i j := by
  simp only [pairSwapFormula,realize_exists,realize_and,realize_orderedPairAt,
    isOrderedPair_iff hz,realize_relAt,swap_spec]
  rfl

theorem pair_bijection {I g S H : M} (h : Partners E (omega hz) H S)
    (hg : IsBijection E g I I) (b : M) :
    ∃ C, IsBijection E C (product hz I (omega hz)) (product hz I (omega hz)) ∧
      (∀ u v, Rel E C u v → ∃ x y i j, u = orderedPair hz x i ∧
        v = orderedPair hz y j ∧ Rel E g x y ∧ Swap E H b x i j) ∧
      ∀ x y i j, Rel E g x y → E i (omega hz) → E j (omega hz) → Swap E H b x i j →
        Rel E C (orderedPair hz x i) (orderedPair hz y j) := by
  let A := product hz I (omega hz)
  let v := extend g (params2 H b)
  let C := graph hz pairSwapFormula v A A
  have hs : ∀ u w, Rel E C u w ↔ E u A ∧ E w A ∧
      ∃ x y i j, u = orderedPair hz x i ∧ w = orderedPair hz y j ∧
        Rel E g x y ∧ Swap E H b x i j := by
    intro u w
    rw [show C = graph hz pairSwapFormula v A A from rfl,rel_graph,pairSwap_spec hz]
  have push : ∀ x y i j, Rel E g x y → E i (omega hz) → E j (omega hz) → Swap E H b x i j →
      Rel E C (orderedPair hz x i) (orderedPair hz y j) := by
    intro x y i j he hi hj hh
    obtain ⟨hx,hy⟩ := rel_typed hz hg.1.1.1.1 he
    exact (hs _ _).mpr ⟨(mem_product hz _ _ _).mpr ⟨x,hx,i,hi,rfl⟩,
      (mem_product hz _ _ _).mpr ⟨y,hy,j,hj,rfl⟩,x,y,i,j,rfl,rfl,he,hh⟩
  refine ⟨C,⟨⟨⟨⟨graph_relation hz pairSwapFormula v A A,?_⟩,?_⟩,?_⟩,?_⟩,
    fun u w hw => ((hs u w).mp hw).2.2,push⟩
  · intro u w z hw hz'
    obtain ⟨_,_,x,y,i,j,rfl,rfl,hxy,hij⟩ := (hs u w).mp hw
    obtain ⟨_,_,a,c,d,e,he,rfl,hac,hde⟩ := (hs _ _).mp hz'
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp he
    rw [hg.1.1.1.2 _ _ _ hxy hac,swap_unique h hij hde]
  · intro u hu
    obtain ⟨x,hx,i,hi,rfl⟩ := (mem_product hz _ _ _).mp hu
    obtain ⟨y,hy⟩ := hg.1.1.2 x hx
    obtain ⟨j,hj,he⟩ := swap_total h b x hi
    exact ⟨_,push x y i j hy hi hj he⟩
  · intro u w z hu hw
    obtain ⟨_,_,x,y,i,j,rfl,rfl,hxy,hij⟩ := (hs u z).mp hu
    obtain ⟨_,_,a,c,d,e,rfl,he,hac,hde⟩ := (hs _ _).mp hw
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp he
    have ex := hg.1.2 _ _ _ hxy hac
    subst a
    rw [swap_unique h (swap_symm hij) (swap_symm hde)]
  · intro w hw
    obtain ⟨y,hy,j,hj,rfl⟩ := (mem_product hz _ _ _).mp hw
    obtain ⟨x,hx⟩ := hg.2 y hy
    obtain ⟨i,hi,he⟩ := swap_total h b x hj
    exact ⟨_,push x y i j hx hi hj (swap_symm he)⟩

theorem displace {I R B g p r b : M} (hg : Automorphism E I R B g)
    (hp : Small hz I p) (hr : Small hz I r) (hb : Small hz I b)
    (hbp : Subset E b p) (hgfix : ∀ x i, E (orderedPair hz x i) b → Rel E g x x) :
    ∃ C, Over hz I R B C g ∧ Fix E C b ∧ ∀ u v, E u p → E v r → Rel E C u v → E u b ∧ u = v := by
  obtain ⟨S,hS,hs,hi⟩ := indices hz (Small.union hz hp hr)
  obtain ⟨H,h⟩ := fresh_partners hz hS hs
  obtain ⟨_,f,_,_,hf⟩ := hb.1
  obtain ⟨C,hC,pre,push⟩ := pair_bijection hz h hg.1 f
  refine ⟨C,⟨hg,hC,?_⟩,?_,?_⟩
  · intro u v x i y j he hu hv
    obtain ⟨a,c,k,l,rfl,rfl,hac,_⟩ := pre _ _ he
    have hx := ((orderedPair_eq_iff hz _ _ _ _).mp ((isOrderedPair_iff hz _ _ _).mp hu)).1
    have hy := ((orderedPair_eq_iff hz _ _ _ _).mp ((isOrderedPair_iff hz _ _ _).mp hv)).1
    exact hx ▸ hy ▸ hac
  · intro u hu
    obtain ⟨x,_,i,hω,rfl⟩ := (mem_product hz _ _ _).mp (hb.2 _ hu)
    obtain ⟨n,hn⟩ := (hf _).mp hu
    have his := hi x i ((mem_binaryUnion hz _ _ _).mpr (Or.inl (hbp _ hu)))
    exact push x x i i (hgfix x i hu) hω hω (fixed h his
      ⟨n,_,hn,(isOrderedPair_iff hz _ _ _).mpr rfl⟩)
  · intro u v hu hv he
    obtain ⟨x,y,i,j,rfl,rfl,hxy,hsw⟩ := pre _ _ he
    have his := hi x i ((mem_binaryUnion hz _ _ _).mpr (Or.inl hu))
    have hjs := hi y j ((mem_binaryUnion hz _ _ _).mpr (Or.inr hv))
    obtain ⟨⟨n,w,hn,hw⟩,rfl⟩ := overlap h his hjs hsw
    rw [(isOrderedPair_iff hz _ _ _).mp hw] at hn
    have hkey := (hf _).mpr ⟨n,hn⟩
    have hxy' := hg.1.1.1.1.2 x x y (hgfix x i hkey) hxy
    exact ⟨hkey,congrArg (fun a => orderedPair hz a i) hxy'⟩

end Berkeley.WGroup
