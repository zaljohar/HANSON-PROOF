import Boffa.BerkeleyWGraphSeq

/-! The cut γ at coordinate ξ is defined by a formula over the cube
and its lexicographic ordering. Strict positivity of every additional
block is witnessed by the first point of that block. -/
namespace Berkeley.WGraph
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOmega InternalOrdinals InternalCardinals InternalWellOrdering
  InternalCumulativeHierarchy InternalSequenceOrder SequenceCompactness InternalOrderTypes
  InternalStageMatching InternalVertexStage InternalFiniteSets InternalGraphNeighborhoods
  InternalPairClosedHull Ranks

variable {M : Type} {E : M → M → Prop} (hz : ZFModel E)
variable {δ ξ η γ β : M}

noncomputable def cutParams (δ : M) : Fin 8 → M :=
  extend (cube hz δ) (extend (tripleOrder hz δ)
    (extend (omega hz) (extend (num hz 0) (extend (num hz 1)
      (extend (num hz 2) (extend (num hz 3) (fun _ => num hz 4)))))))

def rankCutAt {n} (p : Fin 8 → Fin n) (ξ γ : Fin n) : Formula n :=
  let v : Fin 9 → Fin (n+2) :=
    extend 0 (extend ξ.succ.succ (extend (p 2).succ.succ
    (extend (p 3).succ.succ (extend (p 4).succ.succ (extend (p 5).succ.succ
    (extend (p 6).succ.succ (extend (p 7).succ.succ (fun _ => (p 3).succ.succ))))))))
  ((Formula.all (.iff (.member 0 1)
    (.and (.member 0 (p 0).succ.succ) (blockFormula.rename v)))).and
    (orderTypeAt (p 1).succ 0 γ.succ)).exists_

theorem realize_rankCutAt {n} (p : Fin 8 → Fin n) (ξ γ : Fin n) (e : Fin n → M)
    (hp : e ∘ p = cutParams hz δ) :
    Realize E (rankCutAt p ξ γ) e ↔ RankCut hz δ (e ξ) (empty hz) (e γ) := by
  have h (i : Fin 8) : e (p i) = cutParams hz δ i := congrFun hp i
  simp only [rankCutAt,realize_exists,realize_and,Realize,realize_iff,
    realize_rename,realize_orderTypeAt]
  unfold RankCut
  apply exists_congr
  intro A
  apply and_congr
  · unfold Blocks
    apply forall_congr'
    intro z
    apply iff_congr Iff.rfl
    apply and_congr
    · exact iff_of_eq (congrArg (E z) (h 0))
    · let v : Fin 9 → Fin (n+2) :=
        extend 0 (extend ξ.succ.succ (extend (p 2).succ.succ
        (extend (p 3).succ.succ (extend (p 4).succ.succ (extend (p 5).succ.succ
        (extend (p 6).succ.succ (extend (p 7).succ.succ (fun _ => (p 3).succ.succ))))))))
      have eq : extend z (extend A e) ∘ v = extend z (rankParams hz (e ξ) (empty hz)) := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact h 2
        · exact h 3
        · exact h 4
        · exact h 5
        · exact h 6
        · exact h 7
        · exact h 3
      change Realize E blockFormula (extend z (extend A e) ∘ v) ↔ _
      rw [eq]
      simp only [blockFormula,realize_exists,realize_and,realize_or,
        realize_orderedPairAt,Realize,isOrderedPair_iff hz]
      constructor
      · rintro ⟨i,x,y,q,hz',hq,hb⟩
        exact ⟨i,x,y,hz'.trans (congrArg (orderedPair hz i) hq),hb⟩
      · rintro ⟨i,x,y,hz',hb⟩
        exact ⟨i,x,y,_,hz',rfl,hb⟩
  · change IsOrderType E (e (p 1)) A (e γ) ↔ _
    rw [h 1]
    rfl

include hz in
/-- A strictly increasing map of ordinals dominates the identity.
We express it through the two internal isomorphisms to avoid replacement. -/
private theorem earlier {A B r z : M} (hγ : IsOrderType E r A γ)
    (hβ : IsOrderType E r B β) (h : Subset E A B) (hzB : E z B)
    (hbefore : ∀ x, E x A → Rel E r x z) : E γ β := by
  obtain ⟨hγ,f,hf⟩ := hγ
  obtain ⟨hβ,g,hg⟩ := hβ
  let φ : Formula 3 := .all (.all (.implies (relAt 3 1 2)
    (.implies (relAt 4 1 0) (subsetFormula.rename (binaryVars 2 0)))))
  let v := params2 f g
  have spec (i : M) : Realize E φ (extend i v) ↔
      ∀ x y, Rel E f x i → Rel E g x y → Subset E i y := by
    simp only [φ,Realize,realize_relAt,realize_rename,realize_subsetFormula]
    rfl
  have step : ∀ i, E i γ → (∀ j, E j i → Realize E φ (extend j v)) →
      Realize E φ (extend i v) := by
    intro i hi ih
    apply (spec _).mpr
    intro x y hx hy j hj
    obtain ⟨u,hu⟩ := hf.2.1 _ (hγ.1 _ hi _ hj)
    obtain ⟨k,hk⟩ := hg.1.1.2 _ (h _ (rel_typed hz hf.1.1.1.1 hu).1)
    have hky := (hg.2.2 _ _ _ _ hk hy).mp ((hf.2.2 _ _ _ _ hu hx).mpr hj)
    have ho := isOrdinal_of_mem hβ (rel_typed hz hg.1.1.1.1 hy).2
    rcases ordinal_subset_initial hz (isOrdinal_of_mem (isOrdinal_of_mem hγ hi) hj)
      (isOrdinal_of_mem ho hky) ((spec _).mp (ih _ hj) _ _ hu hk) with he|he
    · exact he.symm ▸ hky
    · exact ho.1 _ hky _ he
  have ind := InternalInduction.transitive_bound_induction hz γ
    (fun i j hi hj => hγ.1 i hi j hj) φ v step
  obtain ⟨m,hm⟩ := hg.1.1.2 _ hzB
  have hmβ := (rel_typed hz hg.1.1.1.1 hm).2
  have ho := isOrdinal_of_mem hβ hmβ
  have hsub : Subset E γ m := by
    intro i hi
    obtain ⟨x,hx⟩ := hf.2.1 i hi
    have hxA := (rel_typed hz hf.1.1.1.1 hx).1
    obtain ⟨k,hk⟩ := hg.1.1.2 _ (h _ hxA)
    have hkm := (hg.2.2 _ _ _ _ hk hm).mp (hbefore _ hxA)
    rcases ordinal_subset_initial hz (isOrdinal_of_mem hγ hi) (isOrdinal_of_mem ho hkm)
      ((spec _).mp (ind _ hi) _ _ hx hk) with he|he
    · exact he.symm ▸ hkm
    · exact ho.1 _ hkm _ he
  rcases ordinal_subset_initial hz hγ ho hsub with he|he
  · exact he.symm ▸ hmβ
  · exact hβ.1 _ hmβ _ he

theorem rankCut_strict (hδ : IsCardinal E δ) (hω : E (omega hz) δ)
    (hη : E η δ ∨ η = δ) (hlt : E ξ η)
    (hc : RankCut hz δ ξ (empty hz) γ) (hc' : RankCut hz δ η (empty hz) β) : E γ β := by
  obtain ⟨A,hA,hγ⟩ := hc
  obtain ⟨B,hB,hβ⟩ := hc'
  have hηo : IsOrdinal E η := hη.elim (isOrdinal_of_mem hδ.1) (fun h => h.symm ▸ hδ.1)
  have hξ : E ξ δ := hη.elim (fun h => hδ.1.1 _ h _ hlt) (fun h => h ▸ hlt)
  have numδ (n : ℕ) : E (num hz n) δ := hδ.1.1 _ hω _ (num_mem hz n)
  let z := orderedPair hz (num hz 3) (orderedPair hz ξ (num hz 0))
  have hzc : E z (cube hz δ) := (mem_product hz _ _ _).mpr ⟨_,numδ 3,_,
    (mem_product hz _ _ _).mpr ⟨_,hξ,_,numδ 0,rfl⟩,rfl⟩
  apply earlier hz hγ hβ _ (show E z B from (hB _).mpr
    ⟨hzc,_,_,_,rfl,Or.inr (Or.inr (Or.inl ⟨rfl,hlt,num_mem hz 0⟩))⟩)
  · intro x hx
    obtain ⟨hc,i,j,k,rfl,hi⟩ := (hA _).mp hx
    apply (InternalLexProducts.order_spec hz _ _ _ _ _ _).mpr
    refine ⟨hc,hzc,(InternalLexProducts.lex_pair hz).mpr ?_⟩
    have h23 : E (num hz 2) (num hz 3) := (mem_succ hz _ _).mpr (Or.inr rfl)
    have h13 : E (num hz 1) (num hz 3) := (natural_isOrdinal hz (num_mem hz 3)).1 _ h23 _
      ((mem_succ hz _ _).mpr (Or.inr rfl))
    have h03 : E (num hz 0) (num hz 3) := (natural_isOrdinal hz (num_mem hz 3)).1 _ h13 _
      ((mem_succ hz _ _).mpr (Or.inr rfl))
    rcases hi with ⟨rfl,_⟩|⟨h,_,_⟩|⟨rfl,hj,hk⟩|⟨_,_,hk⟩
    · exact Or.inl ((firstOrder_spec hz _ _ _).mpr ⟨numδ 0,numδ 3,h03⟩)
    · rcases h with rfl|rfl
      · exact Or.inl ((firstOrder_spec hz _ _ _).mpr ⟨numδ 1,numδ 3,h13⟩)
      · exact Or.inl ((firstOrder_spec hz _ _ _).mpr ⟨numδ 2,numδ 3,h23⟩)
    · exact Or.inr ⟨rfl,(InternalOmegaSquared.rel_lexOrder_pair hz (hδ.1.1 _ hξ _ hj)
        (hδ.1.1 _ hω _ hk) hξ (numδ 0)).mpr (Or.inl hj)⟩
    · exact (mem_empty hz _ hk).elim
  · intro x hx
    obtain ⟨hc,i,j,k,he,hi⟩ := (hA _).mp hx
    refine (hB _).mpr ⟨hc,i,j,k,he,?_⟩
    rcases hi with h|h|⟨h,hj,hk⟩|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h,hηo.1 _ hlt _ hj,hk⟩))
    · exact Or.inr (Or.inr (Or.inr h))


theorem sequence_in_cut {S V s : M} (hδ : IsCardinal E δ) (hω : E (omega hz) δ)
    (hs : Sequences E hz δ S) (ht : RankCut hz δ ξ (empty hz) γ)
    (hV : IsLevel E γ V) (h : E s S) : E s V := by
  have hr := (rankCut_domains hz hδ hω ht hV (fun x hx => ((hs x).mp hx).1)).2
  have hv := hr _ ((mem_product hz _ _ _).mpr ⟨s,h,_,empty_mem_omega hz,rfl⟩)
  have tr := isLevel_transitive hz hV
  have h1 := tr _ hv _ ((mem_orderedPair hz _ _ _).mpr (Or.inl rfl))
  exact tr _ h1 _ ((mem_singleton hz _ _).mpr rfl)

theorem payload_mono {U V d : M} (hδ : IsCardinal E δ) (hω : E (omega hz) δ)
    (hη : E η δ ∨ η = δ) (hle : Le E ξ η) (hU : CutLevel hz δ ξ U)
    (hV : CutLevel hz δ η V) (hd : E d U) : E d V := by
  obtain ⟨α,hα,hU⟩ := hU
  obtain ⟨β,hβ,hV⟩ := hV
  apply isLevel_mono hz hU hV _ _ hd
  rcases hle with rfl|h
  · have eq := (rankCut_exists hz δ ξ (empty hz) hδ.1).unique hα hβ
    exact eq ▸ fun _ h => h
  · exact hV.1.1 _ (rankCut_strict hz hδ hω hη h hα hβ)

theorem Data.color_rank {hz : ZFModel E} {S θ D I C f u x c V : M}
    (G : Data hz δ S θ D I C f) (hu : E u S) (hl : AtLevel hz δ u (succ hz (empty hz)) V)
    (hx : E x (vertexDomain hz I (colorGraph hz I C) u))
    (hc : Rel E (colorGraph hz I C) x c) : E c V := by
  obtain ⟨_,v,⟨c',d,hc',hp⟩,hvu⟩ := (mem_vertexDomain hz _ _ _ _).mp hx
  obtain ⟨_,hcC,hr⟩ := (rel_colorGraph hz _ _ _ _).mp hc
  have he := color_unique hz ((rel_colorGraph hz _ _ _ _).mp hc').2.2 hr
  subst c'
  obtain ⟨v',d',W,hpair,hv,⟨ξ,hξ,hW⟩,hd⟩ := (G.colors _).mp hcC
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz v d v' d').mp
    (((isOrderedPair_iff hz _ _ _).mp hp).symm.trans ((isOrderedPair_iff hz _ _ _).mp hpair))
  obtain ⟨η,hη,β,hβ,hV⟩ := hl
  rw [(isOrderedPair_iff hz _ _ _).mp hp]
  apply (pairClosed_iff hz V).mp
    (isLevel_pairClosed hz hV (rankCut_limit hz G.cardinal G.above hβ))
  · exact sequence_in_cut hz G.cardinal G.above G.sequences hβ hV hv
  · exact payload_mono hz G.cardinal G.above
      (Or.inl (rel_typed hz ((G.sequences _).mp hu).1.1.1 hη).2)
      (hvu _ _ _ hξ hη) hW ⟨β,hβ,hV⟩ hd

def colorFormula : Formula 10 :=
  ((orderedPairAt 5 4 3).and ((Formula.member 4 6).and
    ((relAt 4 11 2).and ((rankCutAt (fun i => i.succ.succ.succ.succ.succ.succ.succ) 2 1).and
      ((levelAt 1 0).and (.member 3 0)))))).exists_.exists_.exists_.exists_.exists_

theorem colors_exist {S : M} (hδ : IsCardinal E δ) (hω : E (omega hz) δ)
    (hs : Sequences E hz δ S) {θ D : M} (ht : RankCut hz δ δ (empty hz) θ)
    (hD : IsLevel E θ D) :
    ∃ C, (∀ c, E c C ↔ ∃ u d V, IsOrderedPair E c u d ∧ E u S ∧
      AtLevel hz δ u (succ hz (empty hz)) V ∧ E d V) ∧ Subset E C D := by
  obtain ⟨C,hC⟩ := hz.separation 9 colorFormula (extend S (cutParams hz δ)) D
  refine ⟨C,fun c => ?_,fun c hc => ((hC c).mp hc).1⟩
  rw [hC]
  simp only [colorFormula,realize_exists,realize_and,realize_orderedPairAt,
    realize_levelAt,Realize,realize_relAt]
  have spec (u d ξ γ V : M) : Realize E
      (rankCutAt (fun i => i.succ.succ.succ.succ.succ.succ.succ) 2 1)
      (extend V (extend γ (extend ξ (extend d (extend u
        (extend c (extend S (cutParams hz δ)))))))) ↔ RankCut hz δ ξ (empty hz) γ :=
    realize_rankCutAt hz _ _ _ _ (by funext i; fin_cases i <;> rfl)
  simp only [spec]
  constructor
  · rintro ⟨_,u,d,ξ,γ,V,hp,hu,hξ,hγ,hV,hd⟩
    exact ⟨u,d,V,hp,hu,⟨ξ,hξ,γ,hγ,hV⟩,hd⟩
  · rintro ⟨u,d,V,hp,hu,⟨ξ,hξ,γ,hγ,hV⟩,hd⟩
    refine ⟨?_,u,d,ξ,γ,V,hp,hu,hξ,hγ,hV,hd⟩
    rw [(isOrderedPair_iff hz _ _ _).mp hp]
    apply (pairClosed_iff hz D).mp (isLevel_pairClosed hz hD (rankCut_limit hz hδ hω ht))
    · exact sequence_in_cut hz hδ hω hs ht hD hu
    · exact payload_mono hz hδ hω (Or.inr rfl)
        (Or.inr (rel_typed hz ((hs _).mp hu).1.1.1 hξ).2)
        ⟨γ,hγ,hV⟩ ⟨θ,ht,hD⟩ hd

end Berkeley.WGraph
