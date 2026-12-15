import Boffa.BerkeleyWMarginalMaps

/-! Collecting all the order codes, vector spaces, measures and projection
maps in ground sets by Separation and Replacement. -/
namespace Berkeley.WMarginal

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalFreeUltrafilter InternalFunctionUpdates
  InternalFunctionRestrictions InternalRelationOperations InternalHistoryInvariant
  InternalFiniteSets InternalWellOrders InternalInfiniteCardinals Tensor

universe u
variable {M : Type u} {E : M → M → Prop}

variable (hz : ZFModel E) {a b c r s t κ D C K L U V W X Y Z i j x y f J O : M}

private def validFormula : Formula 4 :=
  .and (.and (enumAt 3 0) (subsetAt 0 2)) <| .and (.exists_ (.member 0 1)) <|
    .and (relationFormula.rename (ternaryVars 1 0 0)) (wellOrderAt 1 0)

theorem exists_codes (J : M) :
    ∃ O, ∀ p, E p O ↔ ∃ a r, p = orderedPair hz a r ∧ Valid hz J a r := by
  let O := graph hz validFormula (params2 J (omega hz)) (power hz J) (power hz (product hz J J))
  have ho (a r : M) : Rel E O a r ↔ Valid hz J a r := by
    have hv : Realize E validFormula (extend a (extend r (params2 J (omega hz)))) ↔
        Valid hz J a r := by
      simp only [validFormula,Valid,Small,realize_and,enum_spec,realize_subsetAt,realize_exists,
        Realize,realize_rename,realize_relationFormula,realize_wellOrderAt]
      rfl
    rw [rel_graph hz,hv,mem_power hz,mem_power hz]
    exact ⟨fun h => h.2.2,fun h => ⟨h.1.2,(relation_iff_subset_product hz _ _ _).mp
      (InternalFunctionUpdates.relation_mono h.2.2.1 h.1.2 h.1.2),h⟩⟩
  refine ⟨O,fun p => ?_⟩
  constructor
  · intro hp
    have hr : IsRelation E O (power hz J) (power hz (product hz J J)) := graph_relation hz _ _ _ _
    obtain ⟨a,_,r,_,he⟩ := hr p hp
    exact ⟨a,r,(isOrderedPair_iff hz _ _ _).mp he,(ho _ _).mp ⟨p,he,hp⟩⟩
  rintro ⟨a,r,rfl,h⟩
  exact (rel_iff_mem_orderedPair hz _ _ _).mp ((ho _ _).mpr h)

noncomputable def unpack (hz : ZFModel E) (p : M) : M × M := by
  classical
  exact if h : ∃ ar : M × M, p = orderedPair hz ar.1 ar.2 then h.choose else (p,p)

theorem unpack_pair (a r : M) : unpack hz (orderedPair hz a r) = (a,r) := by
  have h : ∃ ar : M × M, orderedPair hz a r = orderedPair hz ar.1 ar.2 := ⟨(a,r),rfl⟩
  rw [unpack,dif_pos h]
  obtain ⟨e,f⟩ := (orderedPair_eq_iff hz _ _ _ _).mp h.choose_spec
  exact Prod.ext e.symm f.symm

noncomputable def selected (hz : ZFModel E) (κ U a r : M) : M := by
  classical
  exact if h : ∃ W, Measure hz κ U a r W then h.choose else empty hz

theorem selected_spec (hu : Derived E hz κ C U) (hg : Good hz D κ U)
    (ha : Valid hz J a r) : Measure hz κ U a r (selected hz κ U a r) := by
  have h := (ready hz hu hg ha.1.1 r ha.2.2.2).1
  rw [selected,dif_pos h]
  exact h.choose_spec

theorem select_iff (hu : Derived E hz κ C U) (hg : Good hz D κ U)
    (ha : Valid hz J a r) (W : M) : Measure hz κ U a r W ↔ W = selected hz κ U a r :=
  ⟨fun h => measure_unique hz hu hg ha.1.1 ha.2.2.2 h (selected_spec hz hu hg ha),
    fun e => e.symm ▸ selected_spec hz hu hg ha⟩

def Codes (hz : ZFModel E) (J O : M) : Prop :=
  ∀ p, E p O ↔ ∃ a r, p = orderedPair hz a r ∧ Valid hz J a r

def Table (E : M → M → Prop) (O F : M) (g : M → M) : Prop :=
  ∀ p, E p O → ∀ y, Rel E F p y ↔ y = g p

include hz in
theorem table (O : M) (g : M → M) {n} (φ : Formula (n + 2)) (p : Fin n → M)
    (hs : ∀ x, E x O → ∀ y, Realize E φ (extend x (extend y p)) ↔ y = g x) :
    ∃ F, Table E O F g := by
  have h (x : M) (hx : E x O) : ∃! y, Realize E φ (extend x (extend y p)) :=
    ⟨g x,(hs x hx _).mpr rfl,fun _ => (hs x hx _).mp⟩
  obtain ⟨R,hR⟩ := hz.replacement n φ p O h
  refine ⟨graph hz φ p O R,?_⟩
  intro x hx y
  rw [rel_graph hz,hs _ hx]
  exact ⟨fun h => h.2.2,fun e => ⟨hx,(hR _).mpr ⟨x,hx,(hs _ hx _).mpr e⟩,e⟩⟩

theorem coord_table (ho : Codes hz J O) :
    ∃ F, Table E O F (fun p => (unpack hz p).1) := by
  apply table hz _ _ (.exists_ (orderedPairAt 1 2 0)) Fin.elim0
  intro p hp y
  obtain ⟨a,r,rfl,_⟩ := (ho p).mp hp
  rw [unpack_pair hz]
  simp only [realize_exists,realize_orderedPairAt,isOrderedPair_iff hz]
  exact ⟨fun ⟨s,h⟩ => ((orderedPair_eq_iff hz a r y s).mp h).1.symm,
    fun e => ⟨r, congrArg (fun z => orderedPair hz z r) e.symm⟩⟩

theorem vector_table (ho : Codes hz J O) (κ : M) :
    ∃ F, Table E O F (fun p => vectors hz (unpack hz p).1 κ) := by
  apply table hz _ _ (.exists_ (.exists_ (.and (orderedPairAt 2 1 0) (vectorsAt 1 4 3))))
    (fun _ : Fin 1 => κ)
  intro p hp K
  obtain ⟨a,r,rfl,_⟩ := (ho p).mp hp
  rw [unpack_pair hz]
  simp only [realize_exists,realize_and,realize_orderedPairAt,isOrderedPair_iff hz,vectors_spec]
  change (∃ b s, orderedPair hz a r = orderedPair hz b s ∧ Vectors E b κ K) ↔ K = vectors hz a κ
  constructor
  · rintro ⟨b,s,e,h⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp e
    exact vectors_eq hz h
  rintro rfl
  exact ⟨a,r,rfl,fun x => mem_vectors hz _ _ _⟩

theorem measure_table (ho : Codes hz J O) (hu : Derived E hz κ C U) (hg : Good hz D κ U) :
    ∃ F, Table E O F (fun p => selected hz κ U (unpack hz p).1 (unpack hz p).2) := by
  apply table hz _ _ (.exists_ (.exists_ (.and (orderedPairAt 2 1 0) (measureAt 4 5 1 0 3 6))))
    (extend κ (params2 U (empty hz)))
  intro p hp W
  obtain ⟨a,r,rfl,ha⟩ := (ho p).mp hp
  rw [unpack_pair hz]
  simp only [realize_exists,realize_and,realize_orderedPairAt,isOrderedPair_iff hz]
  constructor
  · rintro ⟨b,s,e,h⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz a r b s).mp e
    exact (select_iff hz hu hg ha _).mp ((measure_spec hz _ _ _ _ _ _ _ rfl).mp h)
  intro e
  exact ⟨a,r,rfl,(measure_spec hz _ _ _ _ _ _ _ rfl).mpr ((select_iff hz hu hg ha _).mpr e)⟩

def orderFormula : Formula 2 :=
  .exists_ <| .exists_ <| .exists_ <| .exists_ <|
    .and (orderedPairAt 4 3 2) <| .and (orderedPairAt 5 1 0) <|
    .and (subsetAt 1 3) <| .all <| .all <| .implies (.member 1 3) <|
    .implies (.member 0 3) <| .iff (relAt 4 1 0) (relAt 2 1 0)

theorem order_table (ho : Codes hz J O) :
    ∃ R, ∀ p q, E p O → E q O → (Rel E R p q ↔
      Extends E (unpack hz p).1 (unpack hz p).2 (unpack hz q).1 (unpack hz q).2) := by
  refine ⟨graph hz orderFormula Fin.elim0 O O,?_⟩
  intro p q hp hq
  rw [rel_graph hz,and_iff_right hp,and_iff_right hq]
  obtain ⟨a,r,rfl,_⟩ := (ho p).mp hp
  obtain ⟨b,s,rfl,_⟩ := (ho q).mp hq
  rw [unpack_pair hz,unpack_pair hz]
  simp only [orderFormula,realize_exists,realize_and,realize_orderedPairAt,isOrderedPair_iff hz,
    realize_subsetAt,Realize,realize_iff,realize_relAt]
  constructor
  · rintro ⟨c,t,d,u,e,e',h⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz a r c t).mp e
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz b s d u).mp e'
    exact h
  exact fun h => ⟨a,r,b,s,rfl,rfl,h⟩

private def projectionFormula : Formula 4 :=
  .exists_ <| .exists_ <| .exists_ <| .exists_ <| .exists_ <|
    .and (orderedPairAt 5 4 3) <| .and (relAt 7 4 2) <| .and (relAt 7 3 1) <|
    .and (relAt 8 3 0) (isProjectionAt 6 2 1 0)

theorem projection_table {DC KC : M} {dom K : M → M}
    (hd : Table E O DC dom) (hk : Table E O KC K) :
    ∃ F, ∀ p q, E p O → E q O → ∀ g, Rel E F (orderedPair hz p q) g ↔
      g = projection hz (K p) (K q) (dom q) := by
  let proj : M → M := fun w =>
    projection hz (K (unpack hz w).1) (K (unpack hz w).2) (dom (unpack hz w).2)
  have spec : ∀ w, E w (product hz O O) → ∀ g,
      Realize E projectionFormula (extend w (extend g (params2 KC DC))) ↔ g = proj w := by
    intro w hw g
    obtain ⟨p,hp,q,hq,rfl⟩ := (mem_product hz _ _ _).mp hw
    unfold proj
    rw [unpack_pair hz]
    simp only [projectionFormula,realize_exists,realize_and,realize_orderedPairAt,
      isOrderedPair_iff hz,realize_relAt,isProjection_spec hz]
    change (∃ x y A B b, orderedPair hz p q = orderedPair hz x y ∧ Rel E KC x A ∧
      Rel E KC y B ∧ Rel E DC y b ∧ g = projection hz A B b) ↔ _
    constructor
    · rintro ⟨x,y,A,B,b,e,hA,hB,hb,hg⟩
      obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp e
      rw [(hk _ hp _).mp hA,(hk _ hq _).mp hB,(hd _ hq _).mp hb] at hg
      exact hg
    exact fun he => ⟨p,q,K p,K q,dom q,rfl,(hk _ hp _).mpr rfl,(hk _ hq _).mpr rfl,
      (hd _ hq _).mpr rfl,he⟩
  obtain ⟨F,hF⟩ := table hz _ _ _ _ spec
  refine ⟨F,fun p q hp hq g => ?_⟩
  rw [hF _ ((mem_product hz _ _ _).mpr ⟨p,hp,q,hq,rfl⟩)]
  unfold proj
  rw [unpack_pair hz]

end Berkeley.WMarginal
