import Boffa.InternalWellOrders
import Boffa.InternalRelationOperations

/-! A well-order on the image of a definable surjection via least preimages. -/
namespace Boffa.InternalWellOrderImage

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalWellOrders InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

def LeastPreimage (E : M → M → Prop) (r f a x : M) : Prop :=
  Rel E f a x ∧ ∀ b, Rel E f b x → ¬ Rel E r b a

def leastPreimageFormula : Formula 4 :=
  (relAt 1 2 3).and (((relAt 2 0 4).implies (relAt 1 0 3).neg).all)

@[simp] theorem realize_leastPreimageFormula (v : Fin 4 → M) :
    Realize E leastPreimageFormula v ↔ LeastPreimage E (v 0) (v 1) (v 2) (v 3) := by
  simp only [leastPreimageFormula,realize_and,Realize,realize_relAt,realize_neg,LeastPreimage]
  rfl

def leastPreimageAt {n : ℕ} (r f a x : Fin n) : Formula n :=
  leastPreimageFormula.rename (fun i => Fin.cases r (Fin.cases f (Fin.cases a (Fin.cases x Fin.elim0))) i)

@[simp] theorem realize_leastPreimageAt {n : ℕ} (r f a x : Fin n) (v : Fin n → M) :
    Realize E (leastPreimageAt r f a x) v ↔ LeastPreimage E (v r) (v f) (v a) (v x) := by
  rw [leastPreimageAt,realize_rename,realize_leastPreimageFormula]
  rfl

variable (hz : ZFModel E)

include hz in
theorem exists_leastPreimage {r f A B x : M} (hr : IsWellOrder E r A)
    (hf : IsRelation E f A B) (hx : ∃ a, Rel E f a x) :
    ∃ a, LeastPreimage E r f a x := by
  obtain ⟨D,hD⟩ := hz.separation 2 (relAt 1 0 2) (params2 f x) A
  have spec a : E a D ↔ Rel E f a x := by
    rw [hD,realize_relAt]
    exact ⟨And.right,fun h => ⟨(rel_typed hz hf h).1,h⟩⟩
  obtain ⟨a,ha,hmin⟩ := hr.2.2.2 D (fun a ha => (rel_typed hz hf ((spec a).mp ha)).1)
    (by obtain ⟨a,ha⟩ := hx; exact ⟨a,(spec a).mpr ha⟩)
  exact ⟨a,(spec a).mp ha,fun b hb => hmin b ((spec b).mpr hb)⟩

include hz in
theorem leastPreimage_unique {r f A B a b x : M} (hr : IsWellOrder E r A)
    (hf : IsRelation E f A B) (ha : LeastPreimage E r f a x) (hb : LeastPreimage E r f b x) :
    a = b := by
  rcases hr.2.2.1 a b (rel_typed hz hf ha.1).1 (rel_typed hz hf hb.1).1 with h | h | h
  · exact (hb.2 a ha.1 h).elim
  · exact h
  · exact (ha.2 b hb.1 h).elim

def ImageLess (E : M → M → Prop) (r f x y : M) : Prop :=
  ∃ a b, LeastPreimage E r f a x ∧ LeastPreimage E r f b y ∧ Rel E r a b

def imageLessFormula : Formula 4 :=
  ((leastPreimageAt 4 5 1 2).and ((leastPreimageAt 4 5 0 3).and (relAt 4 1 0))).exists_.exists_

@[simp] theorem realize_imageLessFormula (v : Fin 4 → M) :
    Realize E imageLessFormula v ↔ ImageLess E (v 2) (v 3) (v 0) (v 1) := by
  simp only [imageLessFormula,realize_exists,realize_and,realize_leastPreimageAt,realize_relAt]
  rfl

noncomputable def order (r f B : M) : M := graph hz imageLessFormula (params2 r f) B B

theorem rel_order (r f B x y : M) :
    Rel E (order hz r f B) x y ↔ E x B ∧ E y B ∧ ImageLess E r f x y := by
  rw [order,rel_graph hz,realize_imageLessFormula]
  rfl

theorem wellOrder {r f A B : M} (hr : IsWellOrder E r A)
    (hf : IsRelation E f A B ∧ IsFunctional E f) (hsur : ∀ x, E x B → ∃ a, Rel E f a x) :
    IsWellOrder E (order hz r f B) B := by
  have spec x y (hx : E x B) (hy : E y B) :
      Rel E (order hz r f B) x y ↔ ImageLess E r f x y :=
    (rel_order hz r f B x y).trans ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx h
    obtain ⟨a,b,ha,hb,hab⟩ := (spec x x hx hx).mp h
    obtain rfl := leastPreimage_unique hz hr hf.1 ha hb
    exact hr.1 a (rel_typed hz hf.1 ha.1).1 hab
  · intro x y z hx hy hz' hxy hyz
    obtain ⟨a,b,ha,hb,hab⟩ := (spec x y hx hy).mp hxy
    obtain ⟨b',c,hb',hc,hbc⟩ := (spec y z hy hz').mp hyz
    obtain rfl := leastPreimage_unique hz hr hf.1 hb hb'
    exact (spec x z hx hz').mpr ⟨a,c,ha,hc,hr.2.1 a b c
      (rel_typed hz hf.1 ha.1).1 (rel_typed hz hf.1 hb.1).1 (rel_typed hz hf.1 hc.1).1 hab hbc⟩
  · intro x y hx hy
    obtain ⟨a,ha⟩ := exists_leastPreimage hz hr hf.1 (hsur x hx)
    obtain ⟨b,hb⟩ := exists_leastPreimage hz hr hf.1 (hsur y hy)
    rcases hr.2.2.1 a b (rel_typed hz hf.1 ha.1).1 (rel_typed hz hf.1 hb.1).1 with h | rfl | h
    · exact Or.inl ((spec x y hx hy).mpr ⟨a,b,ha,hb,h⟩)
    · exact Or.inr (Or.inl (hf.2 a x y ha.1 hb.1))
    · exact Or.inr (Or.inr ((spec y x hy hx).mpr ⟨b,a,hb,ha,h⟩))
  · intro S hS ⟨x,hx⟩
    let φ : Formula 4 :=
      ((leastPreimageAt 2 3 1 0).and (Formula.member 0 4)).exists_
    obtain ⟨T,hT⟩ := hz.separation 3 φ (extend r (extend f (extend S Fin.elim0))) A
    have ts a : E a T ↔ ∃ y, LeastPreimage E r f a y ∧ E y S := by
      rw [hT,show φ = _ from rfl,realize_exists]
      simp only [realize_and,realize_leastPreimageAt,Realize]
      exact ⟨And.right,fun ⟨y,hy,hyS⟩ => ⟨(rel_typed hz hf.1 hy.1).1,y,hy,hyS⟩⟩
    obtain ⟨a,ha⟩ := exists_leastPreimage hz hr hf.1 (hsur x (hS x hx))
    obtain ⟨b,hb,hmin⟩ := hr.2.2.2 T (fun a ha => ((hT a).mp ha).1)
      ⟨a,(ts a).mpr ⟨x,ha,hx⟩⟩
    obtain ⟨y,hy,hyS⟩ := (ts b).mp hb
    refine ⟨y,hyS,fun z hzS hzy => ?_⟩
    obtain ⟨c,d,hc,hd,hcd⟩ := (spec z y (hS z hzS) (hS y hyS)).mp hzy
    have hdb := leastPreimage_unique hz hr hf.1 hd hy
    exact hmin c ((ts c).mpr ⟨z,hc,hzS⟩) (hdb ▸ hcd)

end Boffa.InternalWellOrderImage
