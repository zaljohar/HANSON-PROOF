import Boffa.InternalManuscriptAction
import Boffa.InternalFreshRows
import Boffa.InternalChoiceSelection

namespace Boffa.InternalFreshLabels
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalChoiceSelection InternalCardinals InternalWellOrdering
  InternalCardinality InternalOrdinals InternalBitNames InternalForcingCardinals
  InternalRankReservoir InternalBinaryClosure InternalOmega InternalTripleForcing
  InternalFreshRows InternalFiniteSequences InternalFullNameDecisions

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A partial projection has no more distinct values than inputs.
Choose a represented preimage for each value using ground Choice. -/
theorem project (hZF : ZFModel E) (hAC : Choice E) {A μ : M}
    (hA : Injects E A μ) (K : M) {n : ℕ} (φ : Formula (n+2)) (v : Fin n → M)
    (fn : ∀ x y z, E x A → Realize E φ (extend y (extend x v)) →
      Realize E φ (extend z (extend x v)) → y = z) :
    ∃ S, Injects E S μ ∧ ∀ y, E y S ↔ E y K ∧
      ∃ x, E x A ∧ Realize E φ (extend y (extend x v)) := by
  let ψ := ((Formula.member 0 2).and
    (φ.rename (Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ))))).exists_
  have hs : ∀ y, Realize E ψ (extend y (extend A v)) ↔
      ∃ x, E x A ∧ Realize E φ (extend y (extend x v)) := by
    intro y
    simp only [ψ,realize_exists,realize_and,Realize,realize_rename]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    have he : (fun i : Fin (n+2) => extend x (extend y (extend A v))
        (Fin.cases 1 (Fin.cases 0 (fun j => j.succ.succ.succ)) i)) = extend y (extend x v) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    rw [he]
  obtain ⟨S,hS⟩ := hZF.separation (n+1) ψ (extend A v) K
  obtain ⟨f,hf,hr⟩ := bounded_selection hZF hAC φ v S A
    (fun y hy => (hs y).mp ((hS y).mp hy).2)
  have hi : IsInjection E f S A := ⟨hf,fun y z x hy hz =>
    fn x y z (rel_typed hZF hf.1.1 hy).2 (hr y x hy) (hr z x hz)⟩
  exact ⟨S,injects_trans hZF ⟨f,hi⟩ hA,fun y => (hS y).trans
    (and_congr_right fun _ => hs y)⟩

-- Tag the selected injection with zero or one.
def tagFormula : Formula 6 :=
  (((relAt 3 1 0).and (orderedPairAt 2 5 0)).or
    ((relAt 4 1 0).and (orderedPairAt 2 6 0))).exists_

theorem union_bound (hZF : ZFModel E) (hAC : Choice E) {A B μ : M}
    (ha : Injects E A μ) (hb : Injects E B μ)
    (hω : Subset E (omega hZF) μ) (sq : Injects E (product hZF μ μ) μ) :
    Injects E (binaryUnion hZF A B) μ := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  let v := extend f (extend g (params2 (zero hZF) (one hZF)))
  have spec : ∀ x y, Realize E tagFormula (extend x (extend y v)) ↔
      ∃ a, (Rel E f x a ∧ y = orderedPair hZF (zero hZF) a) ∨
           (Rel E g x a ∧ y = orderedPair hZF (one hZF) a) := by
    intro x y
    simp only [tagFormula,realize_exists,realize_or,realize_and,realize_relAt,
      realize_orderedPairAt,isOrderedPair_iff hZF]
    rfl
  have hz := hω _ (empty_mem_omega hZF)
  have ho : E (one hZF) μ := by
    rw [one_eq_succ_zero]
    exact hω _ (succ_mem_omega hZF (empty_mem_omega hZF))
  obtain ⟨h,hh,hr⟩ := bounded_selection hZF hAC tagFormula v (binaryUnion hZF A B)
    (product hZF μ μ) (by
      intro x hx
      rcases (mem_binaryUnion hZF x A B).mp hx with hx | hx
      · obtain ⟨a,ha⟩ := hf.1.2 x hx
        exact ⟨_,(mem_product hZF _ μ μ).mpr ⟨_,hz,a,(rel_typed hZF hf.1.1.1 ha).2,rfl⟩,
          (spec x _).mpr ⟨a,Or.inl ⟨ha,rfl⟩⟩⟩
      · obtain ⟨a,ha⟩ := hg.1.2 x hx
        exact ⟨_,(mem_product hZF _ μ μ).mpr ⟨_,ho,a,(rel_typed hZF hg.1.1.1 ha).2,rfl⟩,
          (spec x _).mpr ⟨a,Or.inr ⟨ha,rfl⟩⟩⟩)
  refine injects_trans hZF ⟨h,hh,?_⟩ sq
  intro x y z hx hy
  obtain ⟨a,ha⟩ := (spec x z).mp (hr x z hx)
  obtain ⟨b,hb⟩ := (spec y z).mp (hr y z hy)
  rcases ha with ⟨ha,rfl⟩ | ⟨ha,rfl⟩ <;> rcases hb with ⟨hb,e⟩ | ⟨hb,e⟩
  · exact hf.2 x y a ha (((orderedPair_eq_iff hZF _ _ _ _).mp e).2.symm ▸ hb)
  · exact (zero_ne_one hZF ((orderedPair_eq_iff hZF _ _ _ _).mp e).1).elim
  · exact (zero_ne_one hZF ((orderedPair_eq_iff hZF _ _ _ _).mp e).1.symm).elim
  · exact hg.2 x y a ha (((orderedPair_eq_iff hZF _ _ _ _).mp e).2.symm ▸ hb)

theorem fresh_injection (hZF : ZFModel E) (hAC : Choice E) {S K μ X s e : M}
    (hw : Witnesses hZF X K μ s e) (hs : Injects E S μ) :
    ∃ T H, (∀ x, E x T ↔ E x K ∧ ¬ E x S) ∧ IsInjection E H S T := by
  obtain ⟨T,hT⟩ := hZF.separation 1 (Formula.member 0 1).neg (extend S Fin.elim0) K
  have ht : ∀ x, E x T ↔ E x K ∧ ¬ E x S := by
    intro x
    rw [hT,realize_neg]
    rfl
  obtain ⟨hc,f,hf⟩ := isCardinality_cardinality hZF hAC T
  have hm := hw.1.1.1
  have hsub : Subset E μ (cardinality hZF hAC T) := by
    rcases ordinal_trichotomy hZF hm hc.1 with h|h|h
    · exact hc.1.1 _ h
    · exact fun x hx => h ▸ hx
    · have hi := inverse_bijection hZF hf
      have htm : Injects E T μ := injects_mono_target ⟨_,hi.1⟩ (hm.1 _ h)
      have hu := union_bound hZF hAC hs htm hw.2.1 ⟨s,hw.2.2.1⟩
      have hk : Subset E K (binaryUnion hZF S T) := by
        intro x hx
        apply (mem_binaryUnion hZF _ _ _).mpr
        by_cases hxs : E x S
        · exact Or.inl hxs
        · exact Or.inr ((ht x).mpr ⟨hx,hxs⟩)
      exact (hw.1.2.1.2 μ hw.1.2.2.1 (injects_mono_domain hZF hk hu)).elim
  obtain ⟨H,hH⟩ := injects_trans hZF (injects_mono_target hs hsub) ⟨f,hf.1⟩
  exact ⟨T,H,ht,hH⟩

end Boffa.InternalFreshLabels
