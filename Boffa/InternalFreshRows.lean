import Boffa.InternalTripleForcing
import Boffa.InternalCardinals

/-!
# Fresh coordinates and separation of two full generic rows

The coordinate formulas use the actual ground Kuratowski triple. A small
condition cannot cover any complete κ-fiber when κ is an internal cardinal:
otherwise its actual smallness injection, composed with a separated fiber
graph, would inject κ into a member of κ. No external size or finiteness is
used. Fresh updates then give a ground-definable dense test separating any
two distinct row keys.
-/

namespace Boffa.InternalFreshRows

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalForcing InternalFreshConditions
  InternalTripleForcing InternalBitNames InternalCardinals ForcingSemantics

universe u
variable {M : Type u} {E : M → M → Prop}

def IsCoordinate (E : M → M → Prop) (c x i ξ : M) : Prop :=
  ∃ a : M, IsOrderedPair E c x a ∧ IsOrderedPair E a i ξ

/-- Slots `[c,x,i,ξ]`. -/
def coordinateFormula : Formula 4 :=
  ((orderedPairAt 1 2 0).and (orderedPairAt 0 3 4)).exists_

@[simp] theorem realize_coordinateFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E coordinateFormula env ↔
      IsCoordinate E (env 0) (env 1) (env 2) (env 3) := by
  simp only [coordinateFormula, realize_exists, realize_and,
    realize_orderedPairAt, IsCoordinate]
  rfl

def fourVars {n : ℕ} (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

def coordinateAt {n : ℕ} (c x i ξ : Fin n) : Formula n :=
  coordinateFormula.rename (fourVars c x i ξ)

@[simp] theorem realize_coordinateAt (E : M → M → Prop) {n : ℕ}
    (c x i ξ : Fin n) (env : Fin n → M) :
    Realize E (coordinateAt c x i ξ) env ↔
      IsCoordinate E (env c) (env x) (env i) (env ξ) := by
  simp only [coordinateAt, realize_rename, realize_coordinateFormula]
  rfl

theorem isCoordinate_iff (hZF : ZFModel E) (c x i ξ : M) :
    IsCoordinate E c x i ξ ↔ c = triple hZF x i ξ := by
  constructor
  · rintro ⟨a, hca, ha⟩
    have ha' := (isOrderedPair_iff hZF a i ξ).mp ha
    exact ((isOrderedPair_iff hZF c x a).mp hca).trans
      (congrArg (orderedPair hZF x) ha')
  · rintro rfl
    exact ⟨orderedPair hZF i ξ,
      (isOrderedPair_iff hZF _ _ _).mpr rfl,
      (isOrderedPair_iff hZF _ _ _).mpr rfl⟩

def AssignedCoordinate (E : M → M → Prop) (p x i ξ b : M) : Prop :=
  ∃ c : M, IsCoordinate E c x i ξ ∧ Rel E p c b

/-- Slots `[p,x,i,ξ,b]`. -/
def assignedCoordinateFormula : Formula 5 :=
  ((coordinateAt 0 2 3 4).and (relAt 1 0 5)).exists_

@[simp] theorem realize_assignedCoordinateFormula (E : M → M → Prop)
    (env : Fin 5 → M) :
    Realize E assignedCoordinateFormula env ↔
      AssignedCoordinate E (env 0) (env 1) (env 2) (env 3) (env 4) := by
  simp only [assignedCoordinateFormula, realize_exists, realize_and,
    realize_coordinateAt, realize_relAt, AssignedCoordinate]
  rfl

def fiveVars {n : ℕ} (a b c d e : Fin n) : Fin 5 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e Fin.elim0))))

def assignedCoordinateAt {n : ℕ} (p x i ξ b : Fin n) : Formula n :=
  assignedCoordinateFormula.rename (fiveVars p x i ξ b)

@[simp] theorem realize_assignedCoordinateAt (E : M → M → Prop) {n : ℕ}
    (p x i ξ b : Fin n) (env : Fin n → M) :
    Realize E (assignedCoordinateAt p x i ξ b) env ↔
      AssignedCoordinate E (env p) (env x) (env i) (env ξ) (env b) := by
  simp only [assignedCoordinateAt, realize_rename, realize_assignedCoordinateFormula]
  rfl

theorem assignedCoordinate_iff (hZF : ZFModel E) (p x i ξ b : M) :
    AssignedCoordinate E p x i ξ b ↔ Rel E p (triple hZF x i ξ) b := by
  constructor
  · rintro ⟨c, hc, hpc⟩
    exact (isCoordinate_iff hZF c x i ξ).mp hc ▸ hpc
  · intro h
    exact ⟨triple hZF x i ξ, (isCoordinate_iff hZF _ _ _ _).mpr rfl, h⟩

/-- An actual condition leaves some coordinate of every κ-fiber unassigned. -/
theorem exists_fresh_in_fiber (hZF : ZFModel E) {I κ : M}
    (hκ : IsCardinal E κ)
    (p : InternalForcing.Condition hZF (coordinates hZF I κ) (booleans hZF) κ)
    (x i : M) :
    ∃ ξ : M, E ξ κ ∧ ¬ ∃ b : M, Rel E p.val (triple hZF x i ξ) b := by
  classical
  by_contra hn
  have hall : ∀ ξ : M, E ξ κ → ∃ b : M, Rel E p.val (triple hZF x i ξ) b := by
    intro ξ hξ
    by_contra h
    exact hn ⟨ξ, hξ, h⟩
  obtain ⟨_, d, hd, β, hβ, e, he⟩ := condition_small hZF p
  let φ : Formula 4 := coordinateAt 1 2 3 0
  let params : Fin 2 → M := params2 x i
  have hφ : ∀ ξ c : M,
      Realize E φ (extend ξ (extend c params)) ↔ c = triple hZF x i ξ := by
    intro ξ c
    exact (realize_coordinateAt E 1 2 3 0 _).trans (isCoordinate_iff hZF c x i ξ)
  have hinj : IsInjection E (graph hZF φ params κ d) κ d := by
    apply graph_injection hZF φ params κ d
    · intro ξ a b _ _ _ ha hb
      exact ((hφ ξ a).mp ha).trans ((hφ ξ b).mp hb).symm
    · intro ξ hξ
      exact ⟨triple hZF x i ξ, (hd _).mpr (hall ξ hξ), (hφ ξ _).mpr rfl⟩
    · intro ξ η c _ _ _ hξ hη
      exact ((triple_eq_iff hZF x i ξ x i η).mp
        (((hφ ξ c).mp hξ).symm.trans ((hφ η c).mp hη))).2.2
  exact hκ.2 β hβ (injects_trans hZF ⟨_, hinj⟩ ⟨e, he⟩)

/-- The two listed rows disagree at an actual column of κ. -/
def Disagrees (hZF : ZFModel E) (κ p x i y j : M) : Prop :=
  ∃ ξ : M, E ξ κ ∧
    ((Rel E p (triple hZF x i ξ) (zero hZF) ∧
        Rel E p (triple hZF y j ξ) (one hZF)) ∨
      (Rel E p (triple hZF x i ξ) (one hZF) ∧
        Rel E p (triple hZF y j ξ) (zero hZF)))

/-- Slots `[p,x,i,y,j,κ,zero,one]`. -/
def disagreementFormula : Formula 8 :=
  ((Formula.member 0 6).and
    (((assignedCoordinateAt 1 2 3 0 7).and (assignedCoordinateAt 1 4 5 0 8)).or
      ((assignedCoordinateAt 1 2 3 0 8).and (assignedCoordinateAt 1 4 5 0 7)))).exists_

theorem realize_disagreementFormula (hZF : ZFModel E)
    (κ p x i y j : M) :
    Realize E disagreementFormula
      (extend p (extend x (extend i (extend y (extend j
        (extend κ (extend (zero hZF) (extend (one hZF) Fin.elim0)))))))) ↔
      Disagrees hZF κ p x i y j := by
  simp only [disagreementFormula, realize_exists, realize_and,
    realize_or, realize_assignedCoordinateAt]
  change (∃ ξ : M, E ξ κ ∧
    ((AssignedCoordinate E p x i ξ (zero hZF) ∧
        AssignedCoordinate E p y j ξ (one hZF)) ∨
      (AssignedCoordinate E p x i ξ (one hZF) ∧
        AssignedCoordinate E p y j ξ (zero hZF)))) ↔ _
  simp only [assignedCoordinate_iff hZF, Disagrees]

theorem disagreement_dense (hZF : ZFModel E) {I κ : M}
    (hκ : IsCardinal E κ) (hκsucc : SuccessorClosed hZF κ)
    {x i y j : M} (hx : E x I) (hi : E i κ) (hy : E y I) (hj : E j κ)
    (hne : ¬ (x = y ∧ i = j)) :
    Dense (fun p : InternalForcing.Condition hZF (coordinates hZF I κ) (booleans hZF) κ =>
      Disagrees hZF κ p.val x i y j) := by
  classical
  intro p
  obtain ⟨ξ, hξ, hfresh⟩ := exists_fresh_in_fiber hZF hκ p x i
  let a := triple hZF x i ξ
  let b := triple hZF y j ξ
  have ha : E a (coordinates hZF I κ) := triple_mem_coordinates hZF hx hi hξ
  have hb : E b (coordinates hZF I κ) := triple_mem_coordinates hZF hy hj hξ
  have hab : a ≠ b := by
    intro h
    have h' := (triple_eq_iff hZF x i ξ y j ξ).mp h
    exact hne ⟨h'.1, h'.2.1⟩
  have hz : E (zero hZF) (booleans hZF) := codeBool_mem hZF false
  have ho : E (one hZF) (booleans hZF) := codeBool_mem hZF true
  by_cases hbassigned : ∃ c : M, Rel E p.val b c
  · obtain ⟨c, hc⟩ := hbassigned
    have hcB := (rel_typed hZF (condition_partial hZF p).1 hc).2
    rcases (mem_booleans hZF c).mp hcB with hc0 | hc1
    · subst c
      let q := freshExtension hZF hκsucc p a ha (one hZF) ho hfresh
      have hqp : q ≤ p := freshExtension_le hZF hκsucc p a ha (one hZF) ho hfresh
      exact ⟨q, hqp, ξ, hξ, Or.inr
        ⟨rel_freshExtension_at hZF hκsucc p a ha (one hZF) ho hfresh,
          rel_of_le hZF hqp hc⟩⟩
    · subst c
      let q := freshExtension hZF hκsucc p a ha (zero hZF) hz hfresh
      have hqp : q ≤ p := freshExtension_le hZF hκsucc p a ha (zero hZF) hz hfresh
      exact ⟨q, hqp, ξ, hξ, Or.inl
        ⟨rel_freshExtension_at hZF hκsucc p a ha (zero hZF) hz hfresh,
          rel_of_le hZF hqp hc⟩⟩
  · let q := freshExtension hZF hκsucc p a ha (one hZF) ho hfresh
    have hqp : q ≤ p := freshExtension_le hZF hκsucc p a ha (one hZF) ho hfresh
    have hbfresh : ¬ ∃ c : M, Rel E q.val b c := by
      rintro ⟨c, hc⟩
      rcases (rel_freshExtension hZF hκsucc p a ha (one hZF) ho hfresh b c).mp hc with
        hc | ⟨hba, _⟩
      · exact hbassigned ⟨c, hc⟩
      · exact hab hba.symm
    let r := freshExtension hZF hκsucc q b hb (zero hZF) hz hbfresh
    have hrq : r ≤ q := freshExtension_le hZF hκsucc q b hb (zero hZF) hz hbfresh
    exact ⟨r, hrq.trans hqp, ξ, hξ, Or.inr
      ⟨rel_of_le hZF hrq (rel_freshExtension_at hZF hκsucc p a ha (one hZF) ho hfresh),
        rel_freshExtension_at hZF hκsucc q b hb (zero hZF) hz hbfresh⟩⟩

end Boffa.InternalFreshRows
