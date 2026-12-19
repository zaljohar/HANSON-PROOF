import Boffa.InternalFunctionRestrictions
import Boffa.InternalRelationOperations
import Boffa.InternalOrdinalUnions

/-!
# Internal wellorders and their initial segments

Least elements are required only for actual ground subsets of the displayed
carrier. No external well-foundedness of the represented relation is assumed.
-/

namespace Boffa.InternalWellOrders

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFunctionRestrictions InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

def IsWellOrder (E : M → M → Prop) (r A : M) : Prop :=
  (∀ x : M, E x A → ¬ Rel E r x x) ∧
  (∀ x y z : M, E x A → E y A → E z A →
    Rel E r x y → Rel E r y z → Rel E r x z) ∧
  (∀ x y : M, E x A → E y A → Rel E r x y ∨ x = y ∨ Rel E r y x) ∧
  ∀ S : M, Subset E S A → (∃ x : M, E x S) →
    ∃ x : M, E x S ∧ ∀ y : M, E y S → ¬ Rel E r y x

def Downward (E : M → M → Prop) (r A D : M) : Prop :=
  Subset E D A ∧ ∀ x y : M, E x D → E y A → Rel E r y x → E y D

def IsSegment (E : M → M → Prop) (D r A x : M) : Prop :=
  ∀ y : M, E y D ↔ E y A ∧ Rel E r y x

def segmentMemberFormula : Formula 3 := relAt 1 0 2

theorem exists_segment (hZF : ZFModel E) (r A x : M) :
    ∃ D : M, IsSegment E D r A x := by
  obtain ⟨D, hD⟩ := hZF.separation 2 segmentMemberFormula (params2 r x) A
  refine ⟨D, ?_⟩
  intro y
  exact (hD y).trans (and_congr_right fun _ => realize_relAt E 1 0 2 _)

noncomputable def segment (hZF : ZFModel E) (r A x : M) : M :=
  Classical.choose (exists_segment hZF r A x)

theorem mem_segment (hZF : ZFModel E) (r A x y : M) :
    E y (segment hZF r A x) ↔ E y A ∧ Rel E r y x :=
  Classical.choose_spec (exists_segment hZF r A x) y

theorem segment_unique (hZF : ZFModel E) {D S r A x : M}
    (hD : IsSegment E D r A x) (hS : IsSegment E S r A x) : D = S := by
  apply hZF.extensionality
  intro y
  exact (hD y).trans (hS y).symm

def segmentFormula : Formula 4 :=
  .all ((Formula.member 0 1).iff ((Formula.member 0 3).and (relAt 2 0 4)))

@[simp] theorem realize_segmentFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E segmentFormula env ↔ IsSegment E (env 0) (env 1) (env 2) (env 3) := by
  simp only [segmentFormula, Realize, realize_iff, realize_and, realize_relAt, IsSegment]
  rfl

def fourVars {n : ℕ} (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

def segmentAt {n : ℕ} (D r A x : Fin n) : Formula n :=
  segmentFormula.rename (fourVars D r A x)

@[simp] theorem realize_segmentAt (E : M → M → Prop) {n : ℕ}
    (D r A x : Fin n) (env : Fin n → M) :
    Realize E (segmentAt D r A x) env ↔ IsSegment E (env D) (env r) (env A) (env x) := by
  simp only [segmentAt, realize_rename, realize_segmentFormula]
  rfl

def irreflexiveFormula : Formula 2 :=
  .all ((Formula.member 0 2).implies (relAt 1 0 0).neg)

def transitiveOrderFormula : Formula 2 :=
  .all ((Formula.member 0 2).implies
    (.all ((Formula.member 0 3).implies
      (.all ((Formula.member 0 4).implies
        ((relAt 3 2 1).implies ((relAt 3 1 0).implies (relAt 3 2 0))))))))

def totalOrderFormula : Formula 2 :=
  .all ((Formula.member 0 2).implies
    (.all ((Formula.member 0 3).implies
      ((relAt 2 1 0).or ((Formula.equal 1 0).or (relAt 2 0 1))))))

def wellFoundedFormula : Formula 2 :=
  .all (((subsetFormula.rename (binaryVars 0 2)).and
    (Formula.member (n := 4) 0 1).exists_).implies
      (((Formula.member 0 1).and
        (.all ((Formula.member 0 2).implies (relAt 3 0 1).neg))).exists_))

def wellOrderFormula : Formula 2 :=
  irreflexiveFormula.and
    (transitiveOrderFormula.and (totalOrderFormula.and wellFoundedFormula))

@[simp] theorem realize_wellOrderFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E wellOrderFormula env ↔ IsWellOrder E (env 0) (env 1) := by
  simp only [wellOrderFormula, irreflexiveFormula, transitiveOrderFormula,
    totalOrderFormula, wellFoundedFormula, Realize, realize_and, realize_or,
    realize_neg, realize_exists, realize_relAt, realize_rename, realize_subsetFormula,
    IsWellOrder]
  constructor
  · rintro ⟨hir, htr, htot, hleast⟩
    exact ⟨hir, (fun x y z hx hy hz => htr x hx y hy z hz),
      (fun x y hx hy => htot x hx y hy), fun S hS hne => hleast S ⟨hS, hne⟩⟩
  · rintro ⟨hir, htr, htot, hleast⟩
    exact ⟨hir, (fun x hx y hy z hz => htr x y z hx hy hz),
      (fun x hx y hy => htot x y hx hy), fun S h => hleast S h.1 h.2⟩

def wellOrderAt {n : ℕ} (r A : Fin n) : Formula n :=
  wellOrderFormula.rename (binaryVars r A)

@[simp] theorem realize_wellOrderAt (E : M → M → Prop) {n : ℕ}
    (r A : Fin n) (env : Fin n → M) :
    Realize E (wellOrderAt r A) env ↔ IsWellOrder E (env r) (env A) := by
  simp only [wellOrderAt, realize_rename, realize_wellOrderFormula]
  rfl

theorem wellOrder_subset {r A D : M} (hr : IsWellOrder E r A) (hD : Subset E D A) :
    IsWellOrder E r D := by
  refine ⟨fun x hx => hr.1 x (hD x hx), ?_, ?_, ?_⟩
  · intro x y z hx hy hz
    exact hr.2.1 x y z (hD x hx) (hD y hy) (hD z hz)
  · intro x y hx hy
    exact hr.2.2.1 x y (hD x hx) (hD y hy)
  · intro S hS
    exact hr.2.2.2 S (fun x hx => hD x (hS x hx))

theorem segment_downward (hZF : ZFModel E) {r A x : M}
    (hr : IsWellOrder E r A) (hx : E x A) :
    Downward E r A (segment hZF r A x) := by
  refine ⟨fun y hy => ((mem_segment hZF r A x y).mp hy).1, ?_⟩
  intro y z hy hz hzy
  have hy' := (mem_segment hZF r A x y).mp hy
  exact (mem_segment hZF r A x z).mpr
    ⟨hz, hr.2.1 z y x hz hy'.1 hx hzy hy'.2⟩

theorem closed_segment_downward (hZF : ZFModel E) {r A x : M}
    (hr : IsWellOrder E r A) (hx : E x A) :
    Downward E r A (insert hZF x (segment hZF r A x)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases (mem_insert hZF y x _).mp hy with h | h
    · exact h.symm ▸ hx
    · exact ((mem_segment hZF r A x y).mp h).1
  · intro y z hy hz hzy
    apply (mem_insert hZF z x _).mpr
    apply Or.inr
    rcases (mem_insert hZF y x _).mp hy with h | h
    · subst y
      exact (mem_segment hZF r A x z).mpr ⟨hz, hzy⟩
    · exact (segment_downward hZF hr hx).2 y z h hz hzy

/-- Induction is only for a fixed standard formula, by separation of the
actual set of counterexamples. -/
theorem definable_induction (hZF : ZFModel E) {r A : M}
    (hr : IsWellOrder E r A) {n : ℕ} (φ : Formula (n + 1)) (params : Fin n → M)
    (step : ∀ x : M, E x A →
      (∀ y : M, E y A → Rel E r y x → Realize E φ (extend y params)) →
        Realize E φ (extend x params)) :
    ∀ x : M, E x A → Realize E φ (extend x params) := by
  classical
  obtain ⟨S, hS⟩ := hZF.separation n φ.neg params A
  intro x hx
  by_contra hbad
  obtain ⟨y, hyS, hmin⟩ := hr.2.2.2 S
    (fun z hz => ((hS z).mp hz).1) ⟨x, (hS x).mpr ⟨hx, hbad⟩⟩
  have hy := (hS y).mp hyS
  apply hy.2
  apply step y hy.1
  intro z hz hzy
  by_contra hzbad
  exact hmin z ((hS z).mpr ⟨hz, hzbad⟩) hzy

end Boffa.InternalWellOrders
