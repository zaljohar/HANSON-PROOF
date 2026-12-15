import Boffa.BerkeleyWMarginalGood

/-! Coherence under every internal order embedding. The induction splits off
one least coordinate. If it is omitted by the embedding, the outer quantifier
is constant. Otherwise both outer quantifiers agree section by section. -/
namespace Berkeley.WMarginal

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalFreeUltrafilter InternalFunctionUpdates
  InternalFunctionRestrictions InternalRelationOperations InternalHistoryInvariant
  InternalFiniteSets InternalWellOrders InternalInfiniteCardinals Tensor

universe u
variable {M : Type u} {E : M → M → Prop}

variable (hz : ZFModel E) {a b c d r s κ D C K L U V W X Y Z i j x y f : M}

def enumAt {n} (w a : Fin n) : Formula n :=
  .exists_ <| .exists_ <| .and (.member 1 w.succ.succ) <|
    .and (functionFormula.rename (ternaryVars 0 1 a.succ.succ)) <|
      .all <| .iff (.member 0 a.succ.succ.succ) (.exists_ (relAt 2 0 1))

theorem enum_spec {n} (w a : Fin n) (p : Fin n → M) :
    Realize E (enumAt w a) p ↔ Enumerated E (p w) (p a) := by
  simp only [enumAt,Enumerated,IsRange,realize_and,realize_exists,Realize,realize_rename,
    realize_functionFormula,realize_iff,realize_relAt]
  rfl

private def embeddingFormula : Formula 5 :=
  .and (.all (.implies (.member 0 3) (.exists_ (.and (.member 0 2) (relAt 6 1 0))))) <|
    .all <| .all <| .all <| .all <|
    .implies (.member 3 6) <| .implies (.member 2 6) <| .implies (.member 1 4) <|
    .implies (.member 0 4) <| .implies (relAt 8 3 1) <| .implies (relAt 8 2 0) <|
    .and (.iff (.equal 3 2) (.equal 1 0)) (.iff (relAt 7 3 2) (relAt 5 1 0))

private theorem embedding_spec (p : Fin 5 → M) :
    Realize E embeddingFormula p ↔ Embedding E (p 0) (p 1) (p 2) (p 3) (p 4) := by
  simp only [embeddingFormula,Embedding,realize_and,realize_exists,Realize,realize_relAt,realize_iff]
  rfl

private def matchesFormula : Formula 5 :=
  .all <| .all <| .all <| .implies (.member 2 4) <| .implies (.member 1 3) <|
    .implies (relAt 5 2 1) <| .implies (relAt 6 1 0) (relAt 7 2 0)

private theorem matches_spec (p : Fin 5 → M) :
    Realize E matchesFormula p ↔ Matches E (p 0) (p 1) (p 2) (p 3) (p 4) := by
  simp only [matchesFormula,Matches,Realize,realize_relAt]
  rfl

def Marginal (E : M → M → Prop) (a b K L f W Z : M) : Prop :=
  ∀ X Y, Subset E X K → Subset E Y L →
    (∀ x y, E x K → E y L → Matches E a b f x y → (E x X ↔ E y Y)) →
    (E X W ↔ E Y Z)

private def marginalFormula : Formula 7 :=
  .all <| .all <| .implies (subsetAt 1 4) <| .implies (subsetAt 0 5) <| .implies
    (.all <| .all <| .implies (.member 1 6) <| .implies (.member 0 7) <|
      .implies (matchesFormula.rename (InternalHistoryInvariant.fiveVars 4 5 8 1 0)) <|
        .iff (.member 1 3) (.member 0 2))
    (.iff (.member 1 7) (.member 0 8))

private theorem marginal_spec (p : Fin 7 → M) :
    Realize E marginalFormula p ↔ Marginal E (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) := by
  simp only [marginalFormula,Marginal,Realize,realize_subsetAt,realize_rename,matches_spec,realize_iff]
  rfl

def Coherent (hz : ZFModel E) (κ U a : M) : Prop :=
  Enumerated E (omega hz) a →
  ∀ r W b s Z f, IsWellOrder E r a → Measure hz κ U a r W →
    Enumerated E (omega hz) b → IsWellOrder E s b → Measure hz κ U b s Z →
    Embedding E a r b s f →
    Marginal E a b (vectors hz a κ) (vectors hz b κ) f W Z

/-- Context [a,κ,U,∅,ω]. In the main implication the new slots are [f,Z,s,b,W,r]. -/
private def coherentFormula : Formula 5 :=
  .implies (enumAt 4 0) <| .all <| .all <| .all <| .all <| .all <| .all <|
    .implies (wellOrderAt 5 6) <| .implies (measureAt 7 8 6 5 4 9) <|
    .implies (enumAt 10 3) <| .implies (wellOrderAt 2 3) <|
    .implies (measureAt 7 8 3 2 1 9) <|
    .implies (embeddingFormula.rename (InternalHistoryInvariant.fiveVars 6 5 3 2 0)) <|
    .exists_ <| .exists_ <| .and (vectorsAt 8 9 1) <| .and (vectorsAt 5 9 0) <|
      marginalFormula.rename (Fin.cases 8 (Fin.cases 5 (InternalHistoryInvariant.fiveVars 1 0 2 6 3)))

private theorem coherent_spec (κ U a : M) :
    Realize E coherentFormula (extend a (extend κ (extend U (params2 (empty hz) (omega hz))))) ↔
      Coherent hz κ U a := by
  simp only [coherentFormula,Coherent,Realize,enum_spec,realize_wellOrderAt,realize_rename,
    embedding_spec,realize_exists,realize_and,vectors_spec,marginal_spec]
  refine imp_congr_right fun _ => forall_congr' fun r => forall_congr' fun W =>
    forall_congr' fun b => forall_congr' fun s => forall_congr' fun Z => forall_congr' fun f =>
    imp_congr_right fun _ => imp_congr (measure_spec hz _ _ _ _ _ _ _ rfl) <|
    imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr (measure_spec hz _ _ _ _ _ _ _ rfl) <| imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨K,L,hK,hL,hm⟩
    have ek : K = vectors hz a κ := vectors_eq hz hK
    have el : L = vectors hz b κ := vectors_eq hz hL
    subst K L
    exact hm
  · exact fun hm => ⟨_,_,fun _ => mem_vectors hz _ _ _,fun _ => mem_vectors hz _ _ _,hm⟩

theorem exists_slice (K X i t : M) :
    ∃ B, ∀ y, E y B ↔ E y K ∧ E (update hz y i t) X := by
  obtain ⟨B,h⟩ := hz.separation 3 (hitAt 1 0 2 3) (extend X (params2 i t)) K
  exact ⟨B,fun y => by rw [h y,hit_spec hz];rfl⟩

noncomputable def slice (hz : ZFModel E) (K X i t : M) : M :=
  Classical.choose (exists_slice hz K X i t)

theorem mem_slice (K X i t y : M) :
    E y (slice hz K X i t) ↔ E y K ∧ E (update hz y i t) X :=
  Classical.choose_spec (exists_slice hz K X i t) y

theorem slice_sub (K X i t : M) : Subset E (slice hz K X i t) K :=
  fun y hy => ((mem_slice hz _ _ _ _ y).mp hy).1

theorem slice_iff (h : Push hz K i U V W) (hv : Proper E L (fun z => E z V))
    (hx : Subset E X K) :
    E X W ↔ ∃ A, E A U ∧ ∀ t, E t A → E (slice hz L X i t) V := by
  rw [h X]
  constructor
  · rintro ⟨_,A,hA,k⟩
    refine ⟨A,hA,?_⟩
    intro t ht
    obtain ⟨B,hB,l⟩ := k t ht
    exact hv.upward B _ hB (fun y hy =>
      (mem_slice hz _ _ _ _ y).mpr ⟨hv.typed _ hB _ hy,l y hy⟩) (slice_sub hz _ _ _ _)
  · rintro ⟨A,hA,k⟩
    exact ⟨hx,A,hA,fun t ht => ⟨_,k t ht,fun y hy => ((mem_slice hz _ _ _ _ y).mp hy).2⟩⟩

theorem head_embedding (hf : Embedding E a r b s f) (hc : Cut E a i c)
    (hd : Cut E b j d) (hji : Rel E f j i) : Embedding E c r d s f := by
  constructor
  · intro k hk
    obtain ⟨u,hu,hku⟩ := hf.1 k (hd.sub _ hk)
    have hne := ((hd.2 _).mp hk).2
    have hne' : u ≠ i := fun h =>
      hne ((hf.2 _ _ _ _ (hd.sub _ hk) hd.1 hu hc.1 hku hji).1.mpr h)
    exact ⟨u,(hc.2 _).mpr ⟨hu,hne'⟩,hku⟩
  exact fun k l u v hk hl hu hv => hf.2 k l u v (hd.sub _ hk) (hd.sub _ hl) (hc.sub _ hu) (hc.sub _ hv)

theorem head_matches (hf : Embedding E a r b s f) (hc : Cut E a i c)
    (hd : Cut E b j d) (hji : Rel E f j i) (hm : Matches E c d f x y)
    (hx : IsFunction E x c κ) (t : M) : Matches E a b f (update hz x i t) (update hz y j t) := by
  intro k l z hk hl hkl hr
  have e := (hf.2 k j l i hk hd.1 hl hc.1 hkl hji).1
  rw [rel_update hz] at hr ⊢
  rcases hr with hr|⟨he,he'⟩
  · have hli := (rel_typed hz hx.1.1 hr).1
    have hkj : k ≠ j := fun h => ((hc.2 _).mp hli).2 (e.mp h)
    exact Or.inl (hm k l z ((hd.2 _).mpr ⟨hk,hkj⟩) hli hkl hr)
  exact Or.inr ⟨e.mpr he,he'⟩

theorem omit_embedding (hf : Embedding E a r b s f) (hc : Cut E a i c)
    (ho : ¬ ∃ j, E j b ∧ Rel E f j i) : Embedding E c r b s f := by
  constructor
  · intro k hk
    obtain ⟨u,hu,hku⟩ := hf.1 k hk
    have hne : u ≠ i := fun h => ho ⟨k,hk,h ▸ hku⟩
    exact ⟨u,(hc.2 _).mpr ⟨hu,hne⟩,hku⟩
  exact fun k l u v hk hl hu hv => hf.2 k l u v hk hl (hc.sub _ hu) (hc.sub _ hv)

theorem omit_matches (hc : Cut E a i c) (ho : ¬ ∃ j, E j b ∧ Rel E f j i)
    (hm : Matches E c b f x y) (t : M) : Matches E a b f (update hz x i t) y := by
  intro k l z hk hl hkl hr
  have hne : l ≠ i := fun h => ho ⟨k,hk,h ▸ hkl⟩
  exact hm k l z hk ((hc.2 _).mpr ⟨hl,hne⟩) hkl
    (((rel_update hz _ _ _ _ _).mp hr).resolve_right fun h => hne h.1)


theorem empty_marginal (κ U r b s f W Z : M)
    (hW : Measure hz κ U (empty hz) r W)
    (hZ : Measure hz κ U b s Z) (hf : Embedding E (empty hz) r b s f) :
    Marginal E (empty hz) b (vectors hz (empty hz) κ) (vectors hz b κ) f W Z := by
  have hb : b = empty hz := by
    apply empty_unique hz
    intro j hj
    obtain ⟨k,hk,_⟩ := hf.1 _ hj
    exact mem_empty hz _ hk
  subst b
  rw [Measure.start hz hW,Measure.start hz hZ]
  intro X Y hX hY h
  have he : X = Y := by
    apply hz.extensionality
    intro x
    have eq (hx : E x (vectors hz (empty hz) κ)) : E x X ↔ E x Y :=
      h x x hx hx fun i _ _ hi => (mem_empty hz _ hi).elim
    exact ⟨fun hx => (eq (hX x hx)).mp hx, fun hy => (eq (hY x hy)).mpr hy⟩
  rw [he]

theorem coherent (hu : Derived E hz κ C U) (hg : Good hz D κ U)
    (ha : Enumerated E (omega hz) a) : Coherent hz κ U a := by
  apply induction_cut hz ha coherentFormula _ _ (coherent_spec hz κ U)
  intro a ih ha r W b s Z f hr hW hb hs hZ hf
  by_cases he : ∃ i, E i a
  case neg =>
    have e := empty_unique hz (fun i hi => he ⟨i,hi⟩)
    subst a
    exact empty_marginal hz _ _ _ _ _ _ _ _ hW hZ hf
  obtain ⟨i,hi,hle⟩ := hr.2.2.2 a (fun _ h => h) he
  obtain ⟨c,hc⟩ := exists_cut hz hi
  obtain ⟨V,hV,hp⟩ := Measure.peel hz hW hr hc hle
  have hcf := enumerated_sub hz ha hc.sub
  have hcr := wellOrder_subset hr hc.sub
  have hv := ((ready hz hu hg hcf r hcr).2 V hV).1.proper
  have hcog := ih _ _ hc hcf r V
  intro X Y hX hY h
  rw [slice_iff hz hp hv hX]
  by_cases hji : ∃ j, E j b ∧ Rel E f j i
  · obtain ⟨j,hj,hji⟩ := hji
    obtain ⟨d,hd⟩ := exists_cut hz hj
    have hjle : First E b s j := by
      intro k hk hkj
      obtain ⟨l,hl,hkl⟩ := hf.1 _ hk
      exact hle _ hl ((hf.2 _ _ _ _ hk hj hl hi hkl hji).2.mp hkj)
    obtain ⟨T,hT,hp'⟩ := Measure.peel hz hZ hs hd hjle
    have hdf := enumerated_sub hz hb hd.sub
    have hds := wellOrder_subset hs hd.sub
    have ht := ((ready hz hu hg hdf s hds).2 T hT).1.proper
    have hm := hcog d s T f hcr hV hdf hds hT (head_embedding hf hc hd hji)
    rw [slice_iff hz hp' ht hY]
    apply exists_congr
    intro A
    apply and_congr_right
    intro hA
    refine forall_congr' fun t => imp_congr_right fun hta => ?_
    have htκ := hu.free.proper.typed _ hA t hta
    apply hm _ _ (slice_sub hz _ _ _ _) (slice_sub hz _ _ _ _)
    intro x y hx hy hxy
    have hx' := (mem_vectors hz _ _ _).mp hx
    have hy' := (mem_vectors hz _ _ _).mp hy
    have h₁ := (mem_vectors hz _ _ _).mpr (cut_update hz hc hx' htκ)
    have h₂ := (mem_vectors hz _ _ _).mpr (cut_update hz hd hy' htκ)
    rw [mem_slice hz,mem_slice hz,and_iff_right hx,and_iff_right hy]
    exact h _ _ h₁ h₂ (head_matches hz hf hc hd hji hxy hx' t)
  · have hm := hcog b s Z f hcr hV hb hs hZ (omit_embedding hf hc hji)
    have heq (t : M) (ht : E t κ) : E (slice hz (vectors hz c κ) X i t) V ↔ E Y Z := by
      apply hm _ _ (slice_sub hz _ _ _ _) hY
      intro x y hx hy hxy
      have hx' := (mem_vectors hz _ _ _).mp hx
      have h₁ := (mem_vectors hz _ _ _).mpr (cut_update hz hc hx' ht)
      rw [mem_slice hz,and_iff_right hx]
      exact h _ _ h₁ hy (omit_matches hz hc hji hxy t)
    constructor
    · rintro ⟨A,hA,k⟩
      obtain ⟨t,ht⟩ := hu.free.proper.nonempty _ hA
      exact (heq t (hu.free.proper.typed _ hA _ ht)).mp (k t ht)
    exact fun h => ⟨κ,hu.free.proper.whole,fun t ht => (heq t ht).mpr h⟩

noncomputable def diag (hz : ZFModel E) (b : M) : M :=
  graph hz (.equal 0 1) Fin.elim0 b b

theorem rel_diag (b i j : M) : Rel E (diag hz b) i j ↔ E i b ∧ i = j := by
  rw [diag,rel_graph hz]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun ⟨h,e⟩ => ⟨h,e ▸ h,e⟩⟩

theorem identity_embed (h : Extends E a r b s) : Embedding E a r b s (diag hz b) := by
  refine ⟨fun i hi => ⟨i,h.1 i hi,(rel_diag hz _ _ _).mpr ⟨hi,rfl⟩⟩,?_⟩
  intro i j k l hi hj _ _ hik hjl
  have he := ((rel_diag hz _ _ _).mp hik).2
  have he' := ((rel_diag hz _ _ _).mp hjl).2
  subst k l
  exact ⟨Iff.rfl,(h.2 _ _ hi hj).symm⟩

theorem matches_diag (h : Subset E b a) (hx : IsFunction E x a κ)
    (hy : IsFunction E y b κ) (hm : Matches E a b (diag hz b) x y) :
    y = restrict hz x b := by
  have hr := restrict_function hz hx h
  apply graph_ext hz hy.1.1 hr.1.1
  intro i t
  rw [rel_restrict hz]
  constructor
  · intro hi
    have hib := (rel_typed hz hy.1.1 hi).1
    obtain ⟨u,hu⟩ := hx.2 _ (h _ hib)
    have hy' := hm i i u hib (h _ hib) ((rel_diag hz _ _ _).mpr ⟨hib,rfl⟩) hu
    have he := hy.1.2 i u t hy' hi
    subst u
    exact ⟨hu,hib⟩
  · rintro ⟨hr,hib⟩
    exact hm i i t hib (h _ hib) ((rel_diag hz _ _ _).mpr ⟨hib,rfl⟩) hr

theorem measure_unique (hu : Derived E hz κ C U) (hg : Good hz D κ U)
    (ha : Enumerated E (omega hz) a) (hr : IsWellOrder E r a)
    (hW : Measure hz κ U a r W) (hZ : Measure hz κ U a r Z) : W = Z := by
  have hsub : Subset E a a := fun _ h => h
  have emb := identity_embed hz (a := a) (b := a) (r := r) (s := r)
    ⟨hsub,fun _ _ _ _ => Iff.rfl⟩
  have hm := coherent hz hu hg ha ha r W a r Z _ hr hW ha hr hZ emb
  have hw := ((ready hz hu hg ha r hr).2 W hW).1.proper
  have hz' := ((ready hz hu hg ha r hr).2 Z hZ).1.proper
  apply hz.extensionality
  intro X
  have he (h : Subset E X (vectors hz a κ)) : E X W ↔ E X Z := by
    apply hm X X h h
    intro x y hx hy hxy
    have fx := (mem_vectors hz _ _ _).mp hx
    rw [matches_diag hz hsub fx ((mem_vectors hz _ _ _).mp hy) hxy,restrict_eq_self hz fx.1.1]
  exact ⟨fun h => (he (hw.typed _ h)).mp h,fun h => (he (hz'.typed _ h)).mpr h⟩

end Berkeley.WMarginal
