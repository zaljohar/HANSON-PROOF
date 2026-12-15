import Boffa.InternalTupleCollection
import Boffa.InternalFormulaCompilation

namespace Boffa.InternalReflection

open MembershipLanguage InternalSets InternalFunctionFormulas InternalOrdinals
  InternalConstructibleClass InternalClassRelativization InternalSatisfactionHierarchy
  InternalTupleCollection InternalFormulaCompilation

universe u
variable {M : Type u} {E : M → M → Prop}

def Failure {n} (p : Formula (n+1)) (A : M) (b : Fin n → M) (y : M) : Prop :=
  InHierarchy E A y ∧ ¬ RealizeIn E (InHierarchy E A) p (extend y b)

def failureFormula {n} (p : Formula (n+1)) : Formula (n+2) :=
  (inHierarchyAt 0 1).and (hierarchyFormula p).neg

theorem realize_failure {n} (p : Formula (n+1)) (A y : M) (b : Fin n → M) :
    Realize E (failureFormula p) (extend A (extend y b)) ↔ Failure (E := E) p A b y := by
  simp only [failureFormula,realize_and,realize_inHierarchyAt,realize_neg,hierarchy_spec,Failure]
  rfl

def WitnessBound {n} (p : Formula (n+1)) (A V W : M) : Prop :=
  ∀ b : Fin n → M, (∀ i, E (b i) V) →
    (∃ y, Failure (E := E) p A b y) → ∃ y, E y W ∧ Failure (E := E) p A b y

def boundExists {n} (p : Formula (n+1)) (bound : Bool) : Formula (3+n) :=
  let test := (failureFormula p).rename
    (Fin.cases (paramSlot n 0).succ (Fin.cases 0 (fun i => (inputSlot 3 i).succ)))
  (if bound then (Formula.member 0 (paramSlot n 2).succ).and test else test).exists_

theorem boundExists_spec {n} (p : Formula (n+1)) (bound : Bool) (A V W : M) (b : Fin n → M) :
    Realize E (boundExists p bound) (prependValues n b (extend A (extend V (extend W Fin.elim0)))) ↔
      ∃ y, (bound = true → E y W) ∧ Failure (E := E) p A b y := by
  have h (y : M) : (fun i => extend y (prependValues n b (extend A (extend V (extend W Fin.elim0))))
      (Fin.cases (paramSlot n 0).succ (Fin.cases 0 (fun i => (inputSlot 3 i).succ)) i)) =
        extend A (extend y b) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact prepend_param b _ 0
    · refine Fin.cases rfl (fun k => ?_) j
      exact prepend_input b _ k
  cases bound
  · simp [boundExists,realize_exists,realize_rename,h,realize_failure]
  · simp only [boundExists,if_true,realize_exists,realize_and,Realize,realize_rename,h,realize_failure]
    refine exists_congr (fun y => ?_)
    rw [show extend y (prependValues n b (extend A (extend V (extend W Fin.elim0))))
      (paramSlot n 2).succ = W from prepend_param b _ 2]
    change (E y W ∧ Failure p A b y) ↔ _
    simp

/-- Slots `[A,V,W]`. Each valuation in V for which the universal formula
fails in the class has a counterexample in W. -/
def boundFormula {n} (p : Formula (n+1)) : Formula 3 :=
  let inside := conjunction (fun i : Fin n => Formula.member (inputSlot 3 i) (paramSlot n 1))
  (existsInputs n ((inside.and (boundExists p false)).and (boundExists p true).neg)).neg

theorem realize_bound {n} (p : Formula (n+1)) (A V W : M) :
    Realize E (boundFormula p) (extend A (extend V (extend W Fin.elim0))) ↔
      WitnessBound (E := E) p A V W := by
  classical
  simp only [boundFormula,realize_neg,realize_existsInputs,realize_and,realize_conjunction,
    Realize,prepend_input,prepend_param,boundExists_spec,WitnessBound]
  simp only [Bool.false_eq_true,false_implies,true_and,true_implies,not_exists,not_and,not_not]
  constructor
  · intro h b hb hex
    obtain ⟨y,hy⟩ := not_forall.mp (h b ⟨hb,hex⟩)
    exact ⟨y,(Classical.not_imp.mp hy).1,not_not.mp (Classical.not_imp.mp hy).2⟩
  · rintro h b ⟨hb,hex⟩ hn
    obtain ⟨y,hy,hy'⟩ := h b hb hex
    exact hn y hy hy'
 
def ClosedThrough (E : M → M → Prop) : {n : ℕ} → Formula n → M → M → M → Prop
  | _, .falsum, _, _, _ | _, .equal _ _, _, _, _ | _, .member _ _, _, _, _ => True
  | _, .implies p q, A, V, W => ClosedThrough E p A V W ∧ ClosedThrough E q A V W
  | _, .all p, A, V, W => WitnessBound (E := E) p A V W ∧ ClosedThrough E p A V W

def closedFormula : {n : ℕ} → Formula n → Formula 3
  | _, .falsum | _, .equal _ _ | _, .member _ _ => .implies .falsum .falsum
  | _, .implies p q => (closedFormula p).and (closedFormula q)
  | _, .all p => (boundFormula p).and (closedFormula p)

theorem realize_closed {n} (φ : Formula n) (A V W : M) :
    Realize E (closedFormula φ) (extend A (extend V (extend W Fin.elim0))) ↔
      ClosedThrough E φ A V W := by
  induction φ with
  | falsum | equal | member => simp [closedFormula,Realize,ClosedThrough]
  | implies p q ip iq => simp only [closedFormula,realize_and,ClosedThrough,ip,iq]
  | all p ip => simp only [closedFormula,realize_and,ClosedThrough,realize_bound,ip]

theorem closed_mono {n} (φ : Formula n) {A V W V' W' : M}
    (hV : Subset E V' V) (hW : Subset E W W') (h : ClosedThrough E φ A V W) :
    ClosedThrough E φ A V' W' := by
  induction φ with
  | falsum | equal | member => trivial
  | implies p q ip iq => exact ⟨ip h.1,iq h.2⟩
  | all p ip =>
    refine ⟨?_,ip h.2⟩
    intro b hb hex
    obtain ⟨y,hy,hy'⟩ := h.1 b (fun i => hV _ (hb i)) hex
    exact ⟨y,hW _ hy,hy'⟩

theorem exists_witness_bound (hz : ZFModel E) {n} (p : Formula (n+1)) (A V : M) :
    ∃ β W, IsLevel E A β W ∧ WitnessBound (E := E) p A V W := by
  obtain ⟨B,hB⟩ := collect_tuple_witnesses hz (failureFormula p) V A
  obtain ⟨X,hX⟩ := hz.separation 1 (inHierarchyAt 1 0) (fun _ => A) B
  have spec x : E x X ↔ E x B ∧ InHierarchy E A x := by rw [hX,realize_inHierarchyAt]; rfl
  obtain ⟨β,W,_,hW,sub⟩ := exists_stage_bound hz A X (fun x hx => ((spec x).mp hx).2)
  refine ⟨β,W,hW,fun b hb hex => ?_⟩
  obtain ⟨y,hy,hy'⟩ := hB b hb (by simpa only [realize_failure] using hex)
  have hy' := (realize_failure p A y b).mp hy'
  exact ⟨y,sub y ((spec y).mpr ⟨hy,hy'.1⟩),hy'⟩

theorem larger_level (hz : ZFModel E) {A α β V W : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A β W) :
    ∃ δ X, IsLevel E A δ X ∧ Subset E V X ∧ Subset E W X := by
  rcases ordinal_trichotomy hz (isOrdinal_of_isLevel hV) (isOrdinal_of_isLevel hW) with h|h|h
  · exact ⟨β,W,hW,levels_subset_of_mem hz hV hW h,fun _ hx => hx⟩
  · subst β
    have eq := level_unique hz hV hW
    exact ⟨α,W,hW,fun _ hx => eq ▸ hx,fun _ hx => hx⟩
  · exact ⟨α,V,hV,fun _ hx => hx,levels_subset_of_mem hz hW hV h⟩

theorem exists_closed_bound (hz : ZFModel E) {n} (φ : Formula n) (A V : M) :
    ∃ β W, IsLevel E A β W ∧ ClosedThrough E φ A V W := by
  induction φ with
  | falsum | equal | member => exact ⟨_,_,isLevel_zero hz A,True.intro⟩
  | implies p q ip iq =>
    obtain ⟨α,X,hX,pc⟩ := ip
    obtain ⟨β,Y,hY,qc⟩ := iq
    obtain ⟨δ,W,hW,hX',hY'⟩ := larger_level hz hX hY
    exact ⟨δ,W,hW,closed_mono p (fun _ hx => hx) hX' pc,
      closed_mono q (fun _ hx => hx) hY' qc⟩
  | all p ip =>
    obtain ⟨α,X,hX,pc⟩ := ip
    obtain ⟨β,Y,hY,wb⟩ := exists_witness_bound hz p A V
    obtain ⟨δ,W,hW,hX',hY'⟩ := larger_level hz hX hY
    refine ⟨δ,W,hW,?_,closed_mono p (fun _ hx => hx) hX' pc⟩
    intro b hb hex
    obtain ⟨y,hy,hy'⟩ := wb b hb hex
    exact ⟨y,hY' y hy,hy'⟩

theorem reflect_of_closed {n} (φ : Formula n) {A V : M} (sub : ∀ x, E x V → InHierarchy E A x)
    (h : ClosedThrough E φ A V V) (b : Fin n → M) (hb : ∀ i, E (b i) V) :
    RealizeWithin E V φ b ↔ RealizeIn E (InHierarchy E A) φ b := by
  classical
  induction φ with
  | falsum | equal | member => rfl
  | implies p q ip iq => exact imp_congr (ip h.1 b hb) (iq h.2 b hb)
  | all p ip =>
    have step x hx := ip h.2 (extend x b) (Fin.cases hx hb)
    constructor
    · intro hp
      by_contra hn
      obtain ⟨y,hy,hy'⟩ := h.1 b hb (by
        obtain ⟨y,hy⟩ := not_forall.mp hn
        exact ⟨y,(Classical.not_imp.mp hy).1,(Classical.not_imp.mp hy).2⟩)
      exact hy'.2 ((step y hy).mp (hp y hy))
    · exact fun hp x hx => (step x hx).mpr (hp x (sub x hx))

end Boffa.InternalReflection
