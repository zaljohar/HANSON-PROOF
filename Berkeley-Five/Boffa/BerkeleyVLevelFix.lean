import Boffa.BerkeleyVLevelLimit

/-! Rank induction at the critical point of an elementary map of Vη.
The embedding need not fix Δ or a hierarchy graph with domain Δ. -/
namespace Berkeley
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalCardinals InternalInfiniteCardinals
  InternalCumulativeHierarchy InternalFormulaCodes InternalBoundedAbsoluteness
  InternalInduction
universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

variable {T e κ K g Δ η : M}

private def ordinalTest : BoundedFormula 2 :=
  .and (.allIn 0 (.allIn 0 (.member 0 2)))
    (.and (.allIn 0 (.allIn 0 (.allIn 0 (.member 0 2))))
      (.allIn 0 (.allIn 1 (.or (.member 1 0) (.or (.equal 1 0) (.member 0 1))))))

private theorem ordinalTest_spec (x : M) :
    Realize E ordinalTest.toFormula (params2 x x) ↔ IsOrdinal E x := by
  simp only [ordinalTest,BoundedFormula.toFormula_and,realize_and,realize_allIn,
    BoundedFormula.toFormula_or,realize_or,IsOrdinal,InternalOrdinals.Transitive]
  rfl

include hz in
theorem Emb.ordinal (j : Emb E T e) (h : Rel E e κ K) :
    IsOrdinal E κ ↔ IsOrdinal E K :=
  (ordinalTest_spec _).symm.trans ((j.two hz ordinalTest h h).trans (ordinalTest_spec _))

include hz in
theorem Emb.critical_lt (j : Emb E T e) (hκ : IsOrdinal E κ) (h : Rel E e κ K)
    (hm : ¬ Rel E e κ κ) (hf : ∀ x, E x κ → Rel E e x x) : E κ K := by
  rcases ordinal_trichotomy hz hκ ((j.ordinal hz h).mp hκ) with h'|h'|h'
  · exact h'
  · exact (hm (h'.symm ▸ h)).elim
  exact (not_mem_self hz K ((j.mem hz (hf _ h') h).mp h')).elim

theorem level_graph_mem {A B f : M} (hT : IsLevel E η T)
    (hlim : ∀ i, E i η → E (succ hz i) η) (ha : E A T) (hb : E B T)
    (hf : IsRelation E f A B) : E f T := by
  have hab := isLevel_binaryUnion_mem hz hT hlim ha hb
  apply isLevel_downward hz hT (isLevel_power_mem hz hT hlim (isLevel_power_mem hz hT hlim hab))
  intro p hp
  obtain ⟨x,hx,y,hy,hxy⟩ := hf p hp
  rw [(isOrderedPair_iff hz _ _ _).mp hxy]
  exact orderedPair_mem_doublePower hz ((mem_binaryUnion hz _ _ _).mpr (Or.inl hx))
    ((mem_binaryUnion hz _ _ _).mpr (Or.inr hy))

theorem hierarchy_mem (hT : IsLevel E η T)
    (hlim : ∀ i, E i η → E (succ hz i) η) (hΔη : E Δ η)
    (hg : IsHierarchy E g Δ) : E g T := by
  have hΔ := isOrdinal_of_mem hT.1 hΔη
  have hl := isLevel_level hz Δ hΔ
  have hlt := (isLevel_mem_iff hz hT _).mpr ⟨Δ,hΔη,_,hl,fun _ h => h⟩
  apply level_graph_mem hz hT hlim (isLevel_contains_index hz hT _ hΔη) hlt
  intro p hp
  obtain ⟨x,hx,y,hxy⟩ := hg.1.1 p hp
  have hx' := isLevel_of_hierarchy hz hΔ hg hx (show Rel E g x y from ⟨p,hxy,hp⟩)
  exact ⟨x,hx,y,(isLevel_mem_iff hz hl _).mpr ⟨_,hx,_,hx',fun _ h => h⟩,hxy⟩

private def covered : BoundedFormula 3 :=
  .allIn 0 <| .existsIn 2 <| .allIn 2 <| .implies (Emb.graphAt 5 1 0) <|
    .allIn 2 (.member 0 1)

private theorem covered_spec (B i g : M) :
    Realize E covered.toFormula (extend B (params2 i g)) ↔
      ∀ x, E x B → ∃ k, E k i ∧ ∀ C, E C B → Rel E g k C → Subset E x C := by
  simp only [covered,realize_allIn,realize_existsIn,BoundedFormula.toFormula,Realize,
    Emb.realize_graphAt,MembershipLanguage.Subset]
  rfl

private def invariant : Formula 3 :=
  .all <| .implies (relAt 2 1 0) <| .and (relAt 3 0 0) <|
    .all <| .implies (.member 0 1) (relAt 4 0 0)

private theorem invariant_spec (i g e : M) :
    Realize E invariant (extend i (params2 g e)) ↔
      ∀ B, Rel E g i B → Rel E e B B ∧ ∀ x, E x B → Rel E e x x := by
  simp only [invariant,Realize,realize_and,realize_relAt]
  rfl

include hz
/-- If the members of C and C itself are fixed, every subset of C
in the domain of the embedding is fixed by extensionality. -/
theorem Emb.fixes_subset (j : Emb E T e) {C x : M} (hC : Rel E e C C)
    (hfix : ∀ y, E y C → Rel E e y y) (hxt : E x T) (hx : Subset E x C) : Rel E e x x := by
  obtain ⟨X,hX⟩ := j.fn.2 x hxt
  have hXC := (j.incl hz hX hC).mp hx
  have h : X = x := by
    apply hz.extensionality
    intro y
    exact ⟨fun h => (j.mem hz (hfix _ (hXC _ h)) hX).mpr h,
      fun h => (j.mem hz (hfix _ (hx _ h)) hX).mp h⟩
  exact h ▸ hX

/-- Stage induction, with both the level and its members fixed. At a limit
we transfer the rank bound using the *image* hierarchy. Its values below
the current index already agree with the original ones by induction. -/
theorem fixed_cumulative (j : Emb E T e) (hΔ : IsOrdinal E Δ)
    (hκ : E κ Δ) (hfix : ∀ x, E x κ → Rel E e x x) (hg : IsHierarchy E g Δ)
    (hgt : E g T) {α A : M} (hα : E α κ) (hA : IsLevel E α A) :
    Rel E e A A ∧ ∀ x, E x A → Rel E e x x := by
  obtain ⟨G,hG⟩ := j.fn.2 _ hgt
  have ho := isOrdinal_of_mem hΔ hκ
  have aux : ∀ i, E i κ → Realize E invariant (extend i (params2 g e)) := by
    apply transitive_bound_induction hz κ (fun i k hi => ho.1 i hi k)
      invariant (params2 g e)
    intro i hi ih
    apply (invariant_spec i g e).mpr
    intro B hB
    have hiΔ := hΔ.1 _ hκ _ hi
    have hBt : E B T := by
      have hp := j.tr _ hgt _ ((rel_iff_mem_orderedPair hz _ _ _).mp hB)
      have hp' := j.tr _ hp _ ((mem_orderedPair hz (pair hz i B) i B).mpr (Or.inr rfl))
      exact j.tr _ hp' _ ((mem_pair hz _ _ _).mpr (Or.inr rfl))
    have points (x : M) (hx : E x B) : Rel E e x x := by
      obtain ⟨k,hk,C,hC,hxC⟩ := (hg.2 i hiΔ B hB x).mp hx
      obtain ⟨hCC,hc⟩ := (invariant_spec k g e).mp (ih k hk) C hC
      exact j.fixes_subset hz hCC hc (j.tr _ hBt _ hx) hxC
    obtain ⟨Y,hY⟩ := j.fn.2 B hBt
    have hcov : Realize E covered.toFormula (extend B (params2 i g)) := by
      apply (covered_spec B i g).mpr
      intro x hx
      obtain ⟨k,hk,C,hC,hxC⟩ := (hg.2 i hiΔ B hB x).mp hx
      refine ⟨k,hk,?_⟩
      intro Z _ hZ
      exact hg.1.2.1 k C Z hC hZ ▸ hxC
    have cover := (covered_spec _ _ _).mp
      ((j.three hz covered hY (hfix _ hi) hG).mp hcov)
    have eq : Y = B := by
      apply hz.extensionality
      intro x
      refine ⟨?_,fun hx => (j.mem hz (points x hx) hY).mp hx⟩
      intro hx
      obtain ⟨k,hk,hx'⟩ := cover _ hx
      obtain ⟨C,hC⟩ := hg.1.2.2 k (hΔ.1 _ hiΔ _ hk)
      have hCC := ((invariant_spec k g e).mp (ih k hk) C hC).1
      have hCB := (hg.2 i hiΔ B hB C).mpr ⟨k,hk,C,hC,fun _ h => h⟩
      have hCY := (j.mem hz hCC hY).mp hCB
      have hGC := (j.rel hz hG (hfix _ (ho.1 _ hi _ hk)) hCC).mp hC
      exact (hg.2 i hiΔ B hB x).mpr ⟨k,hk,C,hC,hx' C hCY hGC⟩
    exact ⟨eq ▸ hY,points⟩
  have hαΔ := hΔ.1 _ hκ _ hα
  obtain ⟨B,hB⟩ := hg.1.2.2 α hαΔ
  have he := level_unique hz (isLevel_of_hierarchy hz hΔ hg hαΔ hB) hA
  exact (invariant_spec _ _ _).mp (aux _ hα) A (he ▸ hB)

end Berkeley
