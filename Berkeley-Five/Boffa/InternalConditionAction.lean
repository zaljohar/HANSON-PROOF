import Boffa.InternalAtomicAction
import Boffa.InternalWellOrdering

namespace Boffa.InternalConditionAction
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalWellOrdering InternalFunctionUpdates
  InternalNameAssignments InternalGlobalNameActionSpec

universe u
variable {M : Type u} {E : M → M → Prop} {A B κ C P p q : M}

/-- Move inputs by a bijection C on the coordinate set A. -/
noncomputable def move (hZF : ZFModel E) (A B C p : M) : M :=
  compose hZF (inverse hZF C A A) p A B

theorem moved (hZF : ZFModel E) (hc : IsBijection E C A A)
    (hp : IsRelation E p A B) (y b : M) :
    Rel E (move hZF A B C p) y b ↔ ∃ x, Rel E C x y ∧ Rel E p x b := by
  rw [move,rel_compose hZF (inverse_bijection hZF hc).1.1.1.1 hp]
  simp only [rel_inverse hZF hc.1.1.1.1]

theorem move_at (hZF : ZFModel E) (hc : IsBijection E C A A)
    (hp : IsRelation E p A B) {x y : M} (hxy : Rel E C x y) (b : M) :
    Rel E (move hZF A B C p) y b ↔ Rel E p x b := by
  rw [moved hZF hc hp]
  constructor
  · rintro ⟨z,hz,hb⟩
    exact (hc.1.2 z x y hz hxy) ▸ hb
  · exact fun hb => ⟨x,hxy,hb⟩

theorem move_small (hZF : ZFModel E) (hc : IsBijection E C A A)
    (hp : IsSmallPartialFunction E p A B κ) :
    IsSmallPartialFunction E (move hZF A B C p) A B κ := by
  obtain ⟨hp,d,hd,β,hβ,e,he⟩ := hp
  let f := move hZF A B C p
  have hr : IsRelation E f A B := compose_relation hZF _ _ _ _
  have hfun : IsFunctional E f := by
    intro y b c hb hc'
    obtain ⟨x,hx,hb'⟩ := (moved hZF hc hp.1 y b).mp hb
    exact hp.2 x b c hb' ((move_at hZF hc hp.1 hx c).mp hc')
  let D := domain hZF f A
  have hD := isDomain_domain hZF hr
  have hin : ∀ y, E y D → ∃ x, E x d ∧ Rel E C x y := by
    intro y hy
    obtain ⟨b,hb⟩ := (hD y).mp hy
    obtain ⟨x,hx,hb'⟩ := (moved hZF hc hp.1 y b).mp hb
    exact ⟨x,(hd x).mpr ⟨b,hb'⟩,hx⟩
  let v : Fin 1 → M := fun _ => C
  have hi : IsInjection E (graph hZF InternalWellOrdering.inverseFormula v D d) D d := by
    apply graph_injection hZF
    · intro y x z _ _ _ hx hz
      exact hc.1.2 x z y ((realize_inverseFormula E _).mp hx)
        ((realize_inverseFormula E _).mp hz)
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := hin y hy
      exact ⟨x,hx,(realize_inverseFormula E (extend y (extend x v))).mpr hxy⟩
    · intro y z x _ _ _ hy hz
      exact hc.1.1.1.2 x y z ((realize_inverseFormula E _).mp hy)
        ((realize_inverseFormula E _).mp hz)
  exact ⟨⟨hr,hfun⟩,D,hD,β,hβ,_,injection_compose hZF hi he⟩

theorem move_back (hZF : ZFModel E) (hc : IsBijection E C A A)
    (hp : IsRelation E p A B) :
    move hZF A B (inverse hZF C A A) (move hZF A B C p) = p := by
  have h := inverse_bijection hZF hc
  have hr : IsRelation E (move hZF A B C p) A B := compose_relation hZF _ _ _ _
  apply graph_ext hZF (compose_relation hZF _ _ _ _) hp
  intro x b
  change Rel E (move hZF A B (inverse hZF C A A) (move hZF A B C p)) x b ↔ _
  rw [moved hZF h hr]
  constructor
  · rintro ⟨y,hy,hb⟩
    exact (move_at hZF hc hp ((rel_inverse hZF hc.1.1.1.1 y x).mp hy) b).mp hb
  · intro hb
    obtain ⟨y,hy⟩ := hc.1.1.2 x (rel_typed hZF hp hb).1
    exact ⟨y,(rel_inverse hZF hc.1.1.1.1 y x).mpr hy,(move_at hZF hc hp hy b).mpr hb⟩

theorem mono (hZF : ZFModel E) (hc : IsBijection E C A A)
    (hp : IsRelation E p A B) (hq : IsRelation E q A B) (h : Subset E p q) :
    Subset E (move hZF A B C p) (move hZF A B C q) := by
  intro z hz
  obtain ⟨y,_,b,_,hpair⟩ := compose_relation hZF (inverse hZF C A A) p A B z hz
  obtain ⟨x,hx,hb⟩ := (moved hZF hc hp y b).mp ⟨z,hpair,hz⟩
  rw [(isOrderedPair_iff hZF z y b).mp hpair,← rel_iff_mem_orderedPair hZF _ y b]
  exact (moved hZF hc hq y b).mpr ⟨x,hx,rel_mono h hb⟩

def moveFormula : Formula 3 :=
  .all (.all ((relAt 3 1 0).iff ((relAt 5 0 2).and (relAt 3 0 1)).exists_))

theorem move_spec (hZF : ZFModel E) (hc : IsBijection E C A A)
    (hp : IsRelation E p A B) (hq : IsRelation E q A B) :
    Realize E moveFormula (extend p (extend q (extend C Fin.elim0))) ↔
      q = move hZF A B C p := by
  simp only [moveFormula, Realize, realize_iff, realize_exists, realize_and, realize_relAt]
  change (∀ y b, Rel E q y b ↔ ∃ x, Rel E C x y ∧ Rel E p x b) ↔ _
  constructor
  · intro h
    exact graph_ext hZF hq (compose_relation hZF _ _ _ _)
      (fun y b => (h y b).trans (moved hZF hc hp y b).symm)
  · rintro rfl
    exact moved hZF hc hp

theorem exists_lift (hZF : ZFModel E) (hc : IsBijection E C A A)
    (hP : ∀ p, E p P ↔ IsSmallPartialFunction E p A B κ) {r : M}
    (ho : ∀ p q, E p P → E q P → (Rel E r p q ↔ Subset E q p)) :
    ∃ F, ∃ π : M ≃ M, Symmetry E P r F π ∧
      ∀ p, E p P → π p = move hZF A B C p := by
  classical
  let f := fun x => if E x P then move hZF A B C x else x
  have hf : ∀ x, E x P → f x = move hZF A B C x := fun _ hx => if_pos hx
  have ht : ∀ x, E x P → E (f x) P := by
    intro x hx
    rw [hf x hx]
    exact (hP _).mpr (move_small hZF hc ((hP _).mp hx))
  have hi : Function.Injective f := by
    intro x y e
    by_cases hx : E x P
    · have hy : E y P := by
        by_contra hy
        have hy' : f y = y := if_neg hy
        exact hy (hy' ▸ e ▸ ht x hx)
      rw [hf x hx,hf y hy] at e
      have he := congrArg (move hZF A B (inverse hZF C A A)) e
      rwa [move_back hZF hc ((hP x).mp hx).1.1,move_back hZF hc ((hP y).mp hy).1.1] at he
    · have hfx : f x = x := if_neg hx
      by_cases hy : E y P
      · exact (hx (hfx ▸ e.symm ▸ ht y hy)).elim
      · exact hfx.symm.trans (e.trans (if_neg hy))
  have sur : ∀ y, E y P → ∃ x, E x P ∧ f x = y := by
    intro y hy
    let x := move hZF A B (inverse hZF C A A) y
    have hx : E x P := (hP _).mpr (move_small hZF (inverse_bijection hZF hc) ((hP _).mp hy))
    refine ⟨x,hx,?_⟩
    rw [hf x hx]
    have h := inverse_bijection hZF hc
    have hi' : inverse hZF (inverse hZF C A A) A A = C := by
      apply graph_ext hZF (inverse_bijection hZF h).1.1.1.1 hc.1.1.1.1
      intro a b
      rw [rel_inverse hZF h.1.1.1.1,rel_inverse hZF hc.1.1.1.1]
    have he := move_back hZF h ((hP y).mp hy).1.1
    rw [hi'] at he
    exact he
  have hs : Function.Surjective f := by
    intro y
    by_cases hy : E y P
    · obtain ⟨x,_,he⟩ := sur y hy
      exact ⟨x,he⟩
    · exact ⟨y,if_neg hy⟩
  let π := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨graph hZF moveFormula (extend C Fin.elim0) P P,π,⟨⟨ht,?_⟩,?_,?_⟩,hf⟩
  · intro x y hx hy
    rw [rel_graph,move_spec hZF hc ((hP x).mp hx).1.1 ((hP y).mp hy).1.1]
    change _ ↔ y = f x
    rw [hf x hx]
    exact ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩
  · intro y hy
    obtain ⟨x,hx,he⟩ := sur y hy
    change π x = y at he
    rw [← he,π.symm_apply_apply]
    exact hx
  · intro x y hx hy
    change Rel E r (f x) (f y) ↔ _
    rw [ho _ _ (ht x hx) (ht y hy),ho _ _ hx hy]
    rw [hf x hx,hf y hy]
    have a := (hP x).mp hx
    have b := (hP y).mp hy
    refine ⟨fun h => ?_,mono hZF hc b.1.1 a.1.1⟩
    have he := mono hZF (inverse_bijection hZF hc) (move_small hZF hc b).1.1
      (move_small hZF hc a).1.1 h
    rwa [move_back hZF hc b.1.1,move_back hZF hc a.1.1] at he

end Boffa.InternalConditionAction
