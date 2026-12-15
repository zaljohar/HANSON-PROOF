import Boffa

/-! A single Separation instance in the expanded language would contradict
the Scott-cardinal shift. The diagonal uses the automorphism graph as a
predicate and an actual internal bijection as its set parameter. -/
namespace Boffa.BoffaTheory

open MembershipLanguage (MembershipIso ZFModel IsPowerset extend)
open RelationalLogic
open InternalFunctions InternalFunctionFormulas InternalWellOrdering ScottCardinals

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The free slots are the input and the internal bijection. -/
def diagonalFormula : Formula Bool 2 :=
  ((edge true 2 1).and ((pure false (relAt 3 1 0)).and (edge false 2 0).neg)).ex.ex

theorem diagonalFormula_spec (j : MembershipIso E E) (c : ℕ → M) (a f : M) :
    Realize (expand E j) c diagonalFormula (params2 a f) ↔
      ∃ y, Rel E f (j.toEquiv a) y ∧ ¬ E a y := by
  simp only [diagonalFormula, realize_ex, realize_and, pure_spec,
    realize_relAt, RelationalLogic.Formula.neg, edge, Realize, termValue, expand]
  change (∃ b y, j.toEquiv a = b ∧ Rel E f b y ∧ ¬ E a y) ↔ _
  exact ⟨fun ⟨b, y, hb, h⟩ => ⟨y, hb.symm ▸ h⟩,
    fun ⟨y, h⟩ => ⟨j.toEquiv a, y, rfl, h⟩⟩

/-- Full Separation with the graph predicate fails on one specific formula. -/
theorem diagonal_separation_fails (hz : ZFModel E) (j : MembershipIso E E)
    (hshift : ShiftModel E j) (c : ℕ → M) :
    ∃ x f : M, ¬ ∃ d : M, ∀ a,
      E a d ↔ E a x ∧ Realize (expand E j) c diagonalFormula (params2 a f) := by
  obtain ⟨x, k, p, hk, hp, hjk⟩ := hshift
  have hIso := MembershipLanguage.realize_iso j scottFormula (params2 x k)
  have hEnv : (fun i => j.toEquiv (params2 x k i)) = params2 (j.toEquiv x) (j.toEquiv k) := by
    funext i
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun k => k.elim0) i) i
  rw [hEnv] at hIso
  have hjx : Scott E (j.toEquiv x) (j.toEquiv k) :=
    (scott_spec _).mp (hIso.mpr ((scott_spec _).mpr hk))
  obtain ⟨f, hf⟩ := equip_of_same_scott hz hjx hjk
  refine ⟨x, f, ?_⟩
  rintro ⟨d, hd⟩
  have hdp : E d p := (hp d).mpr (fun a ha => ((hd a).mp ha).1)
  obtain ⟨b, hbd⟩ := hf.2 d hdp
  let a := j.toEquiv.symm b
  have hab : j.toEquiv a = b := j.toEquiv.apply_symm_apply b
  have had : Rel E f (j.toEquiv a) d := hab.symm ▸ hbd
  have hax : E a x := (j.map_mem a x).mp (rel_typed hz hf.1.1.1.1 had).1
  have hdiag : E a d ↔ ¬ E a d := by
    refine (hd a).trans ⟨?_, fun h => ⟨hax, (diagonalFormula_spec j c a f).mpr ⟨d, had, h⟩⟩⟩
    rintro ⟨_, h⟩
    obtain ⟨y, hay, hny⟩ := (diagonalFormula_spec j c a f).mp h
    exact (hf.1.1.1.2 (j.toEquiv a) y d hay had) ▸ hny
  have hn : ¬ E a d := fun h => hdiag.mp h h
  exact hn (hdiag.mpr hn)

/-- The expanded first-order theory itself supplies a counterexample to
Separation for the formula above, in every one of its models. -/
theorem model_diagonal_separation_fails (D : Bool → M → M → Prop) (c : ℕ → M)
    (h : ∀ p ∈ theory, Holds D c p) :
    ∃ x f : M, ¬ ∃ d : M, ∀ a,
      D false a d ↔ D false a x ∧ Realize D c diagonalFormula (params2 a f) := by
  obtain ⟨hz, j, hj, hshift⟩ := (models D c).mp h
  rw [← hj]
  exact diagonal_separation_fails hz j hshift c

/-- The Separation sentence for `diagonalFormula`, with the set and the
bijection universally quantified. The innermost slots are the element,
the subset, the bijection, and the original set. -/
def diagonalSeparation : Sentence Bool :=
  .all (.all (.ex (.all
    ((edge false 0 1).iff ((edge false 0 3).and
      (substitute (Fin.cases (.inr 0) (fun _ => .inr 2)) diagonalFormula))))))

theorem diagonalSeparation_spec (D : Bool → M → M → Prop) (c : ℕ → M) :
    Holds D c diagonalSeparation ↔
      ∀ x f : M, ∃ d : M, ∀ a,
        D false a d ↔ D false a x ∧ Realize D c diagonalFormula (params2 a f) := by
  simp only [diagonalSeparation, Realize, realize_ex, realize_iff, realize_and,
    realize_substitute, edge, termValue]
  refine forall_congr' fun x => forall_congr' fun f => exists_congr fun d =>
    forall_congr' fun a => ?_
  let v := extend a (extend d (extend f (extend x Fin.elim0)))
  have hv : (fun i : Fin 2 => Sum.elim c v
      (Fin.cases (.inr 0) (fun _ => .inr 2) i)) = params2 a f := by
    funext i
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
  change (D false a d ↔ D false a x ∧ Realize D c diagonalFormula _) ↔ _
  rw [hv]

/-- The first-order derivation system proves a contradiction after the
single expanded Separation instance is added. -/
theorem diagonalSeparation_contradiction :
    Provable (insert diagonalSeparation theory) .falsum := by
  classical
  by_contra h
  have free : ∀ p ∈ insert diagonalSeparation theory, constants p = ∅ := by
    rintro p (rfl | hp)
    · decide
    · exact theory_constant_free p hp
  obtain ⟨M, _, D, c, hModel⟩ := countable_model free h
  have hTheory : ∀ p ∈ theory, Holds D c p :=
    fun p hp => hModel p (Set.mem_insert_of_mem _ hp)
  obtain ⟨x, f, hFails⟩ := model_diagonal_separation_fails D c hTheory
  exact hFails ((diagonalSeparation_spec D c).mp (hModel _ (Set.mem_insert _ _)) x f)

/-- The original expanded theory proves the negation of the added instance. -/
theorem provable_not_diagonalSeparation : Provable theory diagonalSeparation.neg :=
  Provable.deduction diagonalSeparation_contradiction

end Boffa.BoffaTheory

/-! Consequences on page 9 and the diagonal on page 1. These apply to
any witness of the conclusion, independently of its construction. -/
namespace Berkeley
open Boffa MembershipLanguage ScottCardinals InternalSets BoffaTheory
variable {M : Type} {E : M → M → Prop}

theorem rigid (hz : ZFModel E) (j : MembershipIso E E) (hw : WellFounded E) :
    ∀ x, j.toEquiv x = x := by
  intro x
  induction x using hw.induction with
  | h x ih =>
    apply hz.extensionality
    intro y
    constructor
    · intro hy
      obtain ⟨z,rfl⟩ := j.toEquiv.surjective y
      have hzx := (j.map_mem z x).mp hy
      rw [ih z hzx]
      exact hzx
    · intro hy
      have hm := (j.map_mem y x).mpr hy
      rwa [ih y hy] at hm

theorem externally_ill_founded (hz : ZFModel E) (j : MembershipIso E E)
    (hs : ShiftModel E j) : ¬ WellFounded E := by
  intro hw
  obtain ⟨o,_⟩ := hz.empty_set
  let c : ℕ → M := fun _ => o
  obtain ⟨x,f,hn⟩ := diagonal_separation_fails hz j hs c
  let φ : Formula 2 := ((InternalFunctionFormulas.relAt 2 1 0).and (Formula.member 1 0).neg).exists_
  obtain ⟨d,hd⟩ := hz.separation 1 φ (extend f Fin.elim0) x
  apply hn
  refine ⟨d,fun a => ?_⟩
  rw [hd,diagonalFormula_spec,rigid hz j hw]
  simp only [φ,realize_exists,realize_and,InternalFunctionFormulas.realize_relAt,realize_neg,Realize]
  rfl

theorem scope (h : CountableShift) :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E),
      ZFModel E ∧ ShiftModel E j ∧ ¬ WellFounded E ∧
      ∀ c : ℕ → M, ¬ RelationalLogic.Holds (expand E j) c diagonalSeparation := by
  obtain ⟨K,hK,F,j,hz,hs⟩ := h
  refine ⟨K,hK,F,j,hz,hs,externally_ill_founded hz j hs,?_⟩
  intro c hc
  obtain ⟨x,f,hn⟩ := diagonal_separation_fails hz j hs c
  exact hn ((diagonalSeparation_spec (expand F j) c).mp hc x f)

theorem main_scope (h : ConTwo) :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E),
      ZFModel E ∧ ShiftModel E j ∧ ¬ WellFounded E ∧
      ∀ c : ℕ → M, ¬ RelationalLogic.Holds (expand E j) c diagonalSeparation :=
  scope (Berkeley.main h)

#print axioms main_scope
end Berkeley
