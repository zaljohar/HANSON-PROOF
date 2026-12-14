import Boffa.InternalFunctionRestrictions
import Boffa.InternalFunctionFamilies
import Boffa.InternalInduction

/-!
# Internal induction for descending decision histories

Every history and every sequence in this file is an object of the same
arbitrary membership structure. The induction predicate is supplied by an
explicit standard formula and is proved using Separation and Foundation.
No induction over arbitrary external predicates or external well-foundedness
of the ordinal is assumed.

The step specification has a harmless default on histories that do not yet
satisfy the desired invariant. Internal induction proves that this default
case never occurs along a sequence satisfying the recursion equations.
-/

namespace Boffa.InternalHistoryInvariant

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalFunctionFamilies InternalOrdinals
  InternalInduction

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Every represented prior condition extends the initial condition, and
later represented conditions extend earlier ones. -/
def GoodHistory (E : M → M → Prop) (g I p0 : M) : Prop :=
  IncreasingFamily E g I ∧
    ∀ i p : M, E i I → Rel E g i p → Subset E p0 p

/-- A next condition extends the initial condition and all represented
history values, and belongs to the dense set coded at its index by D. -/
def GoodNext (E : M → M → Prop) (D g i p0 y : M) : Prop :=
  Subset E p0 y ∧
    (∀ j p : M, E j i → Rel E g j p → Subset E p y) ∧
    ∃ d : M, Rel E D i d ∧ E y d

/-- This totalized step can be used by bounded internal Choice recursion.
The default is relevant only off the invariant established below. -/
def DecisionStep (E : M → M → Prop) (D g i p0 y : M) : Prop :=
  (GoodHistory E g i p0 → GoodNext E D g i p0 y) ∧
    (¬ GoodHistory E g i p0 → y = p0)

def subsetAt {n : ℕ} (a b : Fin n) : Formula n :=
  subsetFormula.rename (binaryVars a b)

@[simp]
theorem realize_subsetAt (E : M → M → Prop) {n : ℕ}
    (a b : Fin n) (env : Fin n → M) :
    Realize E (subsetAt a b) env ↔ Subset E (env a) (env b) :=
  (realize_rename E subsetFormula (binaryVars a b) env).trans
    (realize_subsetFormula E (fun j => env (binaryVars a b j)))

/-- Slots `[g,I]`: the represented sequence increases by graph inclusion. -/
def increasingFormula : Formula 2 :=
  .all (.all (.all (.all ((Formula.member 3 5).implies
    ((Formula.member 2 5).implies ((Formula.member 3 2).implies
      ((relAt 4 3 1).implies ((relAt 4 2 0).implies (subsetAt 1 0)))))))))

@[simp]
theorem realize_increasingFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E increasingFormula env ↔ IncreasingFamily E (env 0) (env 1) := by
  simp only [increasingFormula, Realize, realize_relAt, realize_subsetAt,
    IncreasingFamily]
  rfl

def increasingAt {n : ℕ} (g I : Fin n) : Formula n :=
  increasingFormula.rename (binaryVars g I)

@[simp]
theorem realize_increasingAt (E : M → M → Prop) {n : ℕ}
    (g I : Fin n) (env : Fin n → M) :
    Realize E (increasingAt g I) env ↔ IncreasingFamily E (env g) (env I) :=
  (realize_rename E increasingFormula (binaryVars g I) env).trans
    (realize_increasingFormula E (fun j => env (binaryVars g I j)))

/-- Slots `[g,I,p0]`: the complete history invariant. -/
def goodHistoryFormula : Formula 3 :=
  (increasingAt 0 1).and
    (.all (.all ((Formula.member 1 3).implies
      ((relAt 2 1 0).implies (subsetAt 4 0)))))

@[simp]
theorem realize_goodHistoryFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E goodHistoryFormula env ↔ GoodHistory E (env 0) (env 1) (env 2) := by
  simp only [goodHistoryFormula, realize_and, realize_increasingAt,
    Realize, realize_relAt, realize_subsetAt, GoodHistory]
  rfl

def goodHistoryAt {n : ℕ} (g I p0 : Fin n) : Formula n :=
  goodHistoryFormula.rename (ternaryVars g I p0)

@[simp]
theorem realize_goodHistoryAt (E : M → M → Prop) {n : ℕ}
    (g I p0 : Fin n) (env : Fin n → M) :
    Realize E (goodHistoryAt g I p0) env ↔
      GoodHistory E (env g) (env I) (env p0) :=
  (realize_rename E goodHistoryFormula (ternaryVars g I p0) env).trans
    (realize_goodHistoryFormula E (fun j => env (ternaryVars g I p0 j)))

/-- Slots `[D,g,i,p0,y]`: the exact next-condition specification. -/
def goodNextFormula : Formula 5 :=
  (subsetAt 3 4).and
    ((Formula.all (.all ((Formula.member 1 4).implies
      ((relAt 3 1 0).implies (subsetAt 0 6))))).and
      ((relAt 1 3 0).and (Formula.member 5 0)).exists_)

@[simp]
theorem realize_goodNextFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E goodNextFormula env ↔
      GoodNext E (env 0) (env 1) (env 2) (env 3) (env 4) := by
  simp only [goodNextFormula, realize_and, Realize, realize_relAt,
    realize_subsetAt, realize_exists, GoodNext]
  rfl

def fiveVars {n : ℕ} (a b c d e : Fin n) : Fin 5 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e))))

def goodNextAt {n : ℕ} (D g i p0 y : Fin n) : Formula n :=
  goodNextFormula.rename (fiveVars D g i p0 y)

@[simp]
theorem realize_goodNextAt (E : M → M → Prop) {n : ℕ}
    (D g i p0 y : Fin n) (env : Fin n → M) :
    Realize E (goodNextAt D g i p0 y) env ↔
      GoodNext E (env D) (env g) (env i) (env p0) (env y) :=
  (realize_rename E goodNextFormula (fiveVars D g i p0 y) env).trans
    (realize_goodNextFormula E (fun j => env (fiveVars D g i p0 y j)))

/-- Recursion slots `[i,g,y,D,p0]`. The parameter tail is `[D,p0]`. -/
def decisionStepFormula : Formula 5 :=
  ((goodHistoryAt 1 0 4).implies (goodNextAt 3 1 0 4 2)).and
    ((goodHistoryAt 1 0 4).neg.implies (Formula.equal 2 4))

@[simp]
theorem realize_decisionStepFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E decisionStepFormula env ↔
      DecisionStep E (env 3) (env 1) (env 0) (env 4) (env 2) := by
  simp only [decisionStepFormula, realize_and, Realize, realize_goodHistoryAt,
    realize_goodNextAt, realize_neg, DecisionStep]

/-- Slots `[i,D,F,p0]`: every value represented at i satisfies GoodNext
with respect to the full sequence. This is the predicate used in internal
Foundation induction, so its truth set is an actual ground subset. -/
def stageGoodFormula : Formula 4 :=
  .all ((relAt 3 1 0).implies (goodNextAt 2 3 1 4 0))

@[simp]
theorem realize_stageGoodFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E stageGoodFormula env ↔
      ∀ y : M, Rel E (env 2) (env 0) y →
        GoodNext E (env 1) (env 2) (env 0) (env 3) y := by
  simp only [stageGoodFormula, Realize, realize_relAt, realize_goodNextAt]
  rfl

/-- GoodNext refers only to the history below its displayed index.
The actual restriction and the complete sequence therefore give the same
specification. -/
theorem goodNext_restrict_iff (hZF : ZFModel E) (D F i p0 y : M) :
    GoodNext E D (restrict hZF F i) i p0 y ↔ GoodNext E D F i p0 y := by
  constructor
  · rintro ⟨hstart, hall, hmeet⟩
    refine ⟨hstart, ?_, hmeet⟩
    intro j p hji hjp
    exact hall j p hji ((rel_restrict hZF F i j p).mpr ⟨hjp, hji⟩)
  · rintro ⟨hstart, hall, hmeet⟩
    refine ⟨hstart, ?_, hmeet⟩
    intro j p hji hjp
    exact hall j p hji ((rel_restrict hZF F i j p).mp hjp).1

/-- Earlier stage conclusions imply the invariant for the actual restricted
history. All indices quantified here remain internal members of i. -/
theorem goodHistory_restrict_of_previous (hZF : ZFModel E)
    {D F i p0 : M}
    (hprevious : ∀ j : M, E j i → ∀ p : M,
      Rel E F j p → GoodNext E D F j p0 p) :
    GoodHistory E (restrict hZF F i) i p0 := by
  refine ⟨?_, ?_⟩
  · intro j k p q hji hki hjk hjp hkq
    have hpF := ((rel_restrict hZF F i j p).mp hjp).1
    have hqF := ((rel_restrict hZF F i k q).mp hkq).1
    exact (hprevious k hki q hqF).2.1 j p hjk hpF
  · intro j p hji hjp
    exact (hprevious j hji p ((rel_restrict hZF F i j p).mp hjp).1).1

/-- The totalized recursion satisfies the desired invariant at every
internal stage, even when the ordinal is externally ill-founded. The
only induction applied is to the explicit `stageGoodFormula`. -/
theorem decision_invariant (hZF : ZFModel E) {I D F p0 : M}
    (hI : IsOrdinal E I)
    (hrec : ∀ i y : M, E i I → Rel E F i y →
      DecisionStep E D (restrict hZF F i) i p0 y) :
    ∀ i y : M, E i I → Rel E F i y → GoodNext E D F i p0 y := by
  let params : Fin 3 → M := extend D (extend F (extend p0 Fin.elim0))
  have hstage : ∀ i : M, E i I →
      Realize E stageGoodFormula (extend i params) := by
    apply transitive_bound_induction hZF I (fun x y hx hy => hI.1 x hx y hy)
      stageGoodFormula params
    intro i hi ih
    apply (realize_stageGoodFormula E (extend i params)).mpr
    intro y hiy
    apply (goodNext_restrict_iff hZF D F i p0 y).mp
    apply (hrec i y hi hiy).1
    apply goodHistory_restrict_of_previous hZF (D := D)
    intro j hj p hjp
    exact (realize_stageGoodFormula E (extend j params)).mp (ih j hj) p hjp
  intro i y hi hiy
  exact (realize_stageGoodFormula E (extend i params)).mp (hstage i hi) y hiy

/-- The same induction supplies graph inclusion of the represented values
and extension of the initial condition. -/
theorem decision_history (hZF : ZFModel E) {I D F p0 : M}
    (hI : IsOrdinal E I)
    (hrec : ∀ i y : M, E i I → Rel E F i y →
      DecisionStep E D (restrict hZF F i) i p0 y) :
    GoodHistory E F I p0 := by
  have hgood := decision_invariant hZF hI hrec
  refine ⟨?_, ?_⟩
  · intro i j p q hi hj hij hip hjq
    exact (hgood j q hj hjq).2.1 i p hij hip
  · intro i p hi hip
    exact (hgood i p hi hip).1

/-- Every represented stage value belongs to its represented dense-set
value. Density itself is used in constructing the recursive step, not in
this invariant argument. -/
theorem decision_meets (hZF : ZFModel E) {I D F p0 : M}
    (hI : IsOrdinal E I)
    (hrec : ∀ i y : M, E i I → Rel E F i y →
      DecisionStep E D (restrict hZF F i) i p0 y) :
    ∀ i y : M, E i I → Rel E F i y → ∃ d : M, Rel E D i d ∧ E y d := by
  intro i y hi hiy
  exact (decision_invariant hZF hI hrec i y hi hiy).2.2

end Boffa.InternalHistoryInvariant
