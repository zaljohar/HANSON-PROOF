import Boffa.InternalChoiceWellOrdering
import Boffa.InternalRelationOperations

/-!
# Actual internal Cantor--Bernstein bijections

The splitting set is the least ground subset closed under the composite
of the two injections and containing the points outside the reverse range.
It is constructed by first-order Separation, without an external iteration
or an internal Choice assumption. A second actual separated set proves its
fixed-point equation. The final piecewise bijection is an actual graph.
-/

namespace Boffa.InternalCantorBernstein

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalWellOrders InternalWellOrdering
  InternalCardinals InternalChoice

universe u
variable {M : Type u} {E : M → M → Prop}

def Seed (E : M → M → Prop) (x A g : M) : Prop :=
  E x A ∧ ¬ ∃ y : M, Rel E g y x

def seedFormula : Formula 3 :=
  (Formula.member 0 1).and ((relAt 3 0 1).exists_).neg

@[simp] theorem realize_seedFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E seedFormula env ↔ Seed E (env 0) (env 1) (env 2) := by
  simp only [seedFormula, realize_and, realize_neg, realize_exists,
    realize_relAt, Realize, Seed]
  rfl

def seedAt {n : ℕ} (x A g : Fin n) : Formula n :=
  seedFormula.rename (ternaryVars x A g)

@[simp] theorem realize_seedAt (E : M → M → Prop) {n : ℕ}
    (x A g : Fin n) (env : Fin n → M) :
    Realize E (seedAt x A g) env ↔ Seed E (env x) (env A) (env g) := by
  simp only [seedAt, realize_rename, realize_seedFormula]
  rfl

def Closed (E : M → M → Prop) (C A f g : M) : Prop :=
  Subset E C A ∧ (∀ x : M, Seed E x A g → E x C) ∧
    ∀ x : M, E x C → ∀ y z : M, Rel E f x y → Rel E g y z → E z C

def closedFormula : Formula 4 :=
  (subsetFormula.rename (binaryVars 0 1)).and
    ((Formula.all ((seedAt 0 2 4).implies (Formula.member 0 1))).and
      (.all ((Formula.member 0 1).implies
        (.all (.all ((relAt 5 2 1).implies
          ((relAt 6 1 0).implies (Formula.member 0 3))))))))

@[simp] theorem realize_closedFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E closedFormula env ↔ Closed E (env 0) (env 1) (env 2) (env 3) := by
  simp only [closedFormula, realize_and, realize_rename, realize_subsetFormula,
    Realize, realize_seedAt, realize_relAt, Closed]
  rfl

def closedAt {n : ℕ} (C A f g : Fin n) : Formula n :=
  closedFormula.rename (fourVars C A f g)

@[simp] theorem realize_closedAt (E : M → M → Prop) {n : ℕ}
    (C A f g : Fin n) (env : Fin n → M) :
    Realize E (closedAt C A f g) env ↔ Closed E (env C) (env A) (env f) (env g) := by
  simp only [closedAt, realize_rename, realize_closedFormula]
  rfl

/-- Slots `[x,A,f,g]`: x belongs to every internally represented closed subset. -/
def coreMemberFormula : Formula 4 :=
  .all ((closedAt 0 2 3 4).implies (Formula.member 1 0))

@[simp] theorem realize_coreMemberFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E coreMemberFormula env ↔
      ∀ C : M, Closed E C (env 1) (env 2) (env 3) → E (env 0) C := by
  simp only [coreMemberFormula, Realize, realize_closedAt]
  rfl

/-- Slots `[x,C,A,f,g]`: the seed union the composite image of C. -/
def splitStepFormula : Formula 5 :=
  (seedAt 0 2 4).or
    (((Formula.member 1 3).and ((relAt 5 1 0).and (relAt 6 0 2))).exists_.exists_)

@[simp] theorem realize_splitStepFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E splitStepFormula env ↔ Seed E (env 0) (env 2) (env 4) ∨
      ∃ u y : M, E u (env 1) ∧ Rel E (env 3) u y ∧ Rel E (env 4) y (env 0) := by
  simp only [splitStepFormula, realize_or, realize_seedAt, realize_exists,
    realize_and, realize_relAt, Realize]
  rfl

/-- The ground splitting set is constructed with actual Separation instances. -/
theorem exists_split (hZF : ZFModel E) {A B f g : M}
    (hg : IsRelation E g B A) :
    ∃ C : M, Subset E C A ∧ ∀ x : M,
      E x C ↔ Seed E x A g ∨ ∃ u y : M, E u C ∧ Rel E f u y ∧ Rel E g y x := by
  let params : Fin 3 → M := extend A (extend f (extend g Fin.elim0))
  obtain ⟨C, hCraw⟩ := hZF.separation 3 coreMemberFormula params A
  have hC : ∀ x : M, E x C ↔ E x A ∧ ∀ D : M, Closed E D A f g → E x D := by
    intro x
    simpa only [realize_coreMemberFormula] using! hCraw x
  have hCA : Subset E C A := fun x hx => ((hC x).mp hx).1
  have hclosed : Closed E C A f g := by
    refine ⟨hCA, ?_, ?_⟩
    · intro x hx
      exact (hC x).mpr ⟨hx.1, fun D hD => hD.2.1 x hx⟩
    · intro x hx y z hxy hyz
      exact (hC z).mpr ⟨(rel_typed hZF hg hyz).2,
        fun D hD => hD.2.2 x (((hC x).mp hx).2 D hD) y z hxy hyz⟩
  have hleast : ∀ D : M, Closed E D A f g → Subset E C D :=
    fun D hD x hx => ((hC x).mp hx).2 D hD
  let params' : Fin 4 → M := extend C (extend A (extend f (extend g Fin.elim0)))
  obtain ⟨D, hDraw⟩ := hZF.separation 4 splitStepFormula params' A
  have hD : ∀ x : M, E x D ↔ E x A ∧
      (Seed E x A g ∨ ∃ u y : M, E u C ∧ Rel E f u y ∧ Rel E g y x) := by
    intro x
    simpa only [realize_splitStepFormula] using! hDraw x
  have hDC : Subset E D C := by
    intro x hx
    rcases ((hD x).mp hx).2 with hs | ⟨u, y, hu, huy, hyx⟩
    · exact hclosed.2.1 x hs
    · exact hclosed.2.2 u hu y x huy hyx
  have hDclosed : Closed E D A f g := by
    refine ⟨fun x hx => ((hD x).mp hx).1, ?_, ?_⟩
    · intro x hx
      exact (hD x).mpr ⟨hx.1, Or.inl hx⟩
    · intro x hx y z hxy hyz
      exact (hD z).mpr ⟨(rel_typed hZF hg hyz).2,
        Or.inr ⟨x, y, hDC x hx, hxy, hyz⟩⟩
  refine ⟨C, hCA, ?_⟩
  intro x
  constructor
  · intro hx
    exact ((hD x).mp (hleast D hDclosed x hx)).2
  · rintro (hs | ⟨u, y, hu, huy, hyx⟩)
    · exact hclosed.2.1 x hs
    · exact hclosed.2.2 u hu y x huy hyx

def pieceFormula : Formula 5 :=
  ((Formula.member 0 2).and (relAt 3 0 1)).or
    ((Formula.member (n := 5) 0 2).neg.and (relAt 4 1 0))

@[simp] theorem realize_pieceFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E pieceFormula env ↔
      (E (env 0) (env 2) ∧ Rel E (env 3) (env 0) (env 1)) ∨
      (¬ E (env 0) (env 2) ∧ Rel E (env 4) (env 1) (env 0)) := by
  simp only [pieceFormula, realize_or, realize_and, realize_neg, realize_relAt, Realize]

theorem exists_bijection_of_injections (hZF : ZFModel E) {A B f g : M}
    (hf : IsInjection E f A B) (hg : IsInjection E g B A) :
    ∃ h : M, IsBijection E h A B := by
  classical
  obtain ⟨C, _, hC⟩ := exists_split (f := f) hZF hg.1.1.1
  let params : Fin 3 → M := extend C (extend f (extend g Fin.elim0))
  let h := graph hZF pieceFormula params A B
  have hp : ∀ x y : M,
      Realize E pieceFormula (extend x (extend y params)) ↔
        (E x C ∧ Rel E f x y) ∨ (¬ E x C ∧ Rel E g y x) :=
    fun x y => realize_pieceFormula E _
  have hclosed : ∀ x y z : M, E x C → Rel E f x y → Rel E g y z → E z C :=
    fun x y z hx hxy hyz => (hC z).mpr (Or.inr ⟨x, y, hx, hxy, hyz⟩)
  have hfun : IsFunction E h A B := by
    apply graph_function hZF pieceFormula params A B
    · intro x y z _ _ _ hxy hxz
      rcases (hp x y).mp hxy with hy | hy <;>
        rcases (hp x z).mp hxz with hz | hz
      · exact hf.1.1.2 x y z hy.2 hz.2
      · exact False.elim (hz.1 hy.1)
      · exact False.elim (hy.1 hz.1)
      · exact hg.2 y z x hy.2 hz.2
    · intro x hx
      by_cases hc : E x C
      · obtain ⟨y, hxy⟩ := hf.1.2 x hx
        exact ⟨y, (rel_typed hZF hf.1.1.1 hxy).2, (hp x y).mpr (Or.inl ⟨hc, hxy⟩)⟩
      · have hex : ∃ y : M, Rel E g y x := by
          by_contra hn
          exact hc ((hC x).mpr (Or.inl ⟨hx, hn⟩))
        obtain ⟨y, hyx⟩ := hex
        exact ⟨y, (rel_typed hZF hg.1.1.1 hyx).1, (hp x y).mpr (Or.inr ⟨hc, hyx⟩)⟩
  have hrel : ∀ x y : M, Rel E h x y →
      (E x C ∧ Rel E f x y) ∨ (¬ E x C ∧ Rel E g y x) := by
    intro x y hxy
    exact (hp x y).mp ((rel_graph hZF pieceFormula params A B x y).mp hxy).2.2
  refine ⟨h, ⟨hfun, ?_⟩, ?_⟩
  · intro x y z hxz hyz
    rcases hrel x z hxz with hx | hx <;> rcases hrel y z hyz with hy | hy
    · exact hf.2 x y z hx.2 hy.2
    · exact False.elim (hy.1 (hclosed x z y hx.1 hx.2 hy.2))
    · exact False.elim (hx.1 (hclosed y z x hy.1 hy.2 hx.2))
    · exact hg.1.1.2 z x y hx.2 hy.2
  · intro y hy
    obtain ⟨x, hyx⟩ := hg.1.2 y hy
    have hx := (rel_typed hZF hg.1.1.1 hyx).2
    by_cases hc : E x C
    · rcases (hC x).mp hc with hs | ⟨u, v, hu, huv, hvx⟩
      · exact False.elim (hs.2 ⟨y, hyx⟩)
      · have hvy := hg.2 v y x hvx hyx
        subst v
        refine ⟨u, (rel_graph hZF pieceFormula params A B u y).mpr ?_⟩
        exact ⟨(rel_typed hZF hf.1.1.1 huv).1, hy, (hp u y).mpr (Or.inl ⟨hu, huv⟩)⟩
    · refine ⟨x, (rel_graph hZF pieceFormula params A B x y).mpr ?_⟩
      exact ⟨hx, hy, (hp x y).mpr (Or.inr ⟨hc, hyx⟩)⟩

theorem exists_bijection_of_mutual (hZF : ZFModel E) {A B : M}
    (hAB : Injects E A B) (hBA : Injects E B A) : ∃ h : M, IsBijection E h A B := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBA
  exact exists_bijection_of_injections hZF hf hg

theorem exists_cardinal_bijection (hZF : ZFModel E) (hAC : Choice E) (A : M) :
    ∃ μ f : M, IsCardinal E μ ∧ IsBijection E f μ A := by
  obtain ⟨μ, hμ, hAμ, hμA⟩ :=
    InternalChoiceWellOrdering.exists_cardinal_representation hZF hAC A
  obtain ⟨f, hf⟩ := exists_bijection_of_mutual hZF hμA hAμ
  exact ⟨μ, f, hμ, hf⟩

end Boffa.InternalCantorBernstein
