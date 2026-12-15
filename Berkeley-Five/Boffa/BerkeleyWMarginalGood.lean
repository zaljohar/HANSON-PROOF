import Boffa.BerkeleyWMarginalHistory

/-! Existence, homogeneity and coordinate separation of the ordered measures. -/
namespace Berkeley.WMarginal

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalFreeUltrafilter InternalFunctionUpdates
  InternalFunctionRestrictions InternalRelationOperations InternalHistoryInvariant
  InternalFiniteSets InternalWellOrders InternalInfiniteCardinals Tensor

universe u
variable {M : Type u} {E : M → M → Prop}

variable (hz : ZFModel E) {a b r s κ D C K L U V W X Y i x y : M}

/-- The diagonal case avoids a prescribed value. The off-diagonal case
distinguishes the two coordinates. -/
def Separates (E : M → M → Prop) (a V : M) : Prop :=
  ∀ i j z, E i a → E j a → ∀ X, E X V → ∃ x, E x X ∧
    ∀ t, Rel E x i t → ((i = j → t ≠ z) ∧ (i ≠ j → ¬ Rel E x j t))

def separatesFormula : Formula 2 :=
  .all <| .all <| .all <| .implies (.member 2 3) <| .implies (.member 1 3) <|
    .all <| .implies (.member 0 5) <| .exists_ <| .and (.member 0 1) <|
    .all <| .implies (relAt 1 5 0) <|
      .and (.implies (.equal 5 4) (.neg (.equal 0 3)))
        (.implies (.neg (.equal 5 4)) (.neg (relAt 1 4 0)))

theorem separates_spec (p : Fin 2 → M) :
    Realize E separatesFormula p ↔ Separates E (p 0) (p 1) := by
  simp only [separatesFormula,Separates,Realize,realize_exists,realize_and,realize_relAt,realize_neg]
  rfl

theorem avoid (hu : Derived E hz κ C U) (hX : E X U) (z : M) :
    ∃ t, E t X ∧ t ≠ z := by
  by_contra! he
  obtain ⟨x,hx⟩ := hu.free.proper.nonempty _ hX
  have hzκ : E z κ := he x hx ▸ hu.free.proper.typed _ hX _ hx
  exact hu.nonprincipal _ hzκ (hu.free.proper.upward X _ hX
    (fun t ht => (mem_singleton hz _ _).mpr (he _ ht))
    (fun t ht => ((mem_singleton hz _ _).mp ht).symm ▸ hzκ))

theorem separates_push (hc : Cut E a i b)
    (hu : Derived E hz κ C U) (hv : Good hz D (vectors hz b κ) V) (hs : Separates E b V)
    (hw : Push hz (vectors hz a κ) i U V W) : Separates E a W := by
  intro j k z hj hk X hX
  obtain ⟨_,A,hA,h⟩ := (hw _).mp hX
  obtain ⟨t,ht,htz⟩ := avoid hz hu hA z
  obtain ⟨B,hB,l⟩ := h t ht
  have keep (y : M) (hy : E y B) (j u : M) (hj : j ≠ i)
      (hr : Rel E (update hz y i t) j u) : Rel E y j u :=
    ((rel_update hz _ _ _ _ _).mp hr).resolve_right fun h => hj h.1
  have headVal (y : M) (hy : E y B) (u : M)
      (hr : Rel E (update hz y i t) i u) : u = t :=
    (cut_update hz hc ((mem_vectors hz _ _ _).mp (hv.proper.typed _ hB y hy))
      (hu.free.proper.typed _ hA t ht)).1.2 _ _ _ hr (rel_update_at hz _ _ _)
  by_cases ej : j = i
  · subst j
    by_cases ek : k = i
    · subst k
      obtain ⟨y,hy⟩ := hv.proper.nonempty _ hB
      refine ⟨_,l y hy,fun u hr => ⟨fun _ e => htz ((headVal _ hy _ hr).symm.trans e),
        fun h => (h rfl).elim⟩⟩
    have hkb := (hc.2 _).mpr ⟨hk,ek⟩
    obtain ⟨y,hy,v⟩ := hs k k t hkb hkb B hB
    refine ⟨_,l y hy,fun u hr => ⟨fun e => (ek e.symm).elim,fun _ hr' => ?_⟩⟩
    exact (v _ (keep _ hy _ _ ek hr')).1 rfl (headVal _ hy _ hr)
  have hjb := (hc.2 _).mpr ⟨hj,ej⟩
  by_cases ek : k = i
  · subst k
    obtain ⟨y,hy,v⟩ := hs j j t hjb hjb B hB
    refine ⟨_,l y hy,fun u hr => ⟨fun e => (ej e).elim,fun _ hr' => ?_⟩⟩
    exact (v _ (keep _ hy _ _ ej hr)).1 rfl (headVal _ hy _ hr')
  obtain ⟨y,hy,v⟩ := hs j k z hjb ((hc.2 _).mpr ⟨hk,ek⟩) B hB
  refine ⟨_,l y hy,?_⟩
  intro u hr
  have w := v _ (keep _ hy _ _ ej hr)
  exact ⟨w.1,fun e h' => w.2 e (keep _ hy _ _ ek h')⟩

private def goodFormula : Formula 3 :=
  .and (properAt 0 1) (.all (.implies (functionFormula.rename (ternaryVars 0 1 3))
    (.exists_ (.exists_ (.and (.member 1 5) (.and (.member 0 4)
      (.all (.implies (.member 0 1) (relAt 3 0 2)))))))))

private theorem good_spec (p : Fin 3 → M) (h : p 2 = power hz D) :
    Realize E goodFormula p ↔ Good hz D (p 0) (p 1) := by
  simp only [goodFormula,realize_and,realize_properAt,Realize,realize_rename,
    realize_functionFormula,realize_exists,realize_relAt]
  constructor
  · rintro ⟨hp,hc⟩
    refine ⟨hp,?_⟩
    rw [← h]
    exact hc
  · intro hh
    have hc := hh.homogeneous
    rw [← h] at hc
    exact ⟨hh.proper,hc⟩

def Ready (hz : ZFModel E) (κ U D a : M) : Prop :=
  ∀ r, IsWellOrder E r a →
    (∃ W, Measure hz κ U a r W) ∧
    ∀ W, Measure hz κ U a r W → Good hz D (vectors hz a κ) W ∧ Separates E a W

/-- Context [a,κ,U,∅,P(D)]. -/
private def readyFormula : Formula 5 :=
  .all <| .implies (wellOrderAt 0 1) <|
    .and (.exists_ (measureAt 3 4 2 1 0 5)) <|
    .all <| .implies (measureAt 3 4 2 1 0 5) <|
    .exists_ <| .and (vectorsAt 3 4 0) <|
      .and (goodFormula.rename (ternaryVars 0 1 7))
        (separatesFormula.rename (binaryVars 3 1))

private theorem ready_spec (κ U D a : M) :
    Realize E readyFormula (extend a (extend κ (extend U (params2 (empty hz) (power hz D))))) ↔
      Ready hz κ U D a := by
  simp only [readyFormula,Ready,Realize,realize_wellOrderAt,realize_and,realize_exists,
    realize_rename,vectors_spec,separates_spec]
  refine forall_congr' fun r => imp_congr_right fun _ => and_congr (exists_congr fun W => ?_)
    (forall_congr' fun W => imp_congr (measure_spec hz _ _ _ _ _ _ _ rfl) ?_)
  · exact measure_spec hz _ _ _ _ _ _ _ rfl
  constructor
  · rintro ⟨K,hK,hg,hs⟩
    have he : K = vectors hz a κ := vectors_eq hz hK
    subst K
    exact ⟨(good_spec hz _ (D := D) rfl).mp hg,hs⟩
  · rintro ⟨hg,hs⟩
    exact ⟨vectors hz a κ,fun x => mem_vectors hz _ _ _,(good_spec hz _ (D := D) rfl).mpr hg,hs⟩

theorem ready (hu : Derived E hz κ C U) (hg : Good hz D κ U)
    (ha : Enumerated E (omega hz) a) : Ready hz κ U D a := by
  apply induction_cut hz ha readyFormula _ _ (ready_spec hz κ U D)
  intro a ih r hr
  by_cases he : ∃ i, E i a
  · obtain ⟨i,hi,hle⟩ := hr.2.2.2 a (fun _ h => h) he
    obtain ⟨b,hc⟩ := exists_cut hz hi
    obtain ⟨⟨V,hv⟩,hall⟩ := ih _ _ hc r (wellOrder_subset hr hc.sub)
    constructor
    · obtain ⟨W,hW⟩ := exists_push hz (vectors hz a κ) i U V
      exact ⟨W,Measure.advance hz hv hc hle hW⟩
    intro W hW
    obtain ⟨T,ht,hp⟩ := Measure.peel hz hW hr hc hle
    obtain ⟨htg,hts⟩ := hall T ht
    exact ⟨good_push hz hc hg htg hp,separates_push hz hc hu htg hts hp⟩
  have e := empty_unique hz (fun x hx => he ⟨x,hx⟩)
  subst a
  refine ⟨⟨_,measure_empty hz κ U r⟩,?_⟩
  intro W hw
  rw [Measure.start hz hw]
  exact ⟨good_empty hz D κ,fun i _ _ hi => (mem_empty hz _ hi).elim⟩

end Berkeley.WMarginal
