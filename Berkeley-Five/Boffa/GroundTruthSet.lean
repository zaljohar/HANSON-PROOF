import Boffa.GroundForcing

/-!
# Ground sets representing uniformly decided bounded truth

Separation inside an arbitrary ground membership structure constructs a
ground set representing positive forcing on the specified name codes. If a condition
decides every instance in the specified ground bound, this actual ground set
represents truth uniformly in all ground-generic quotients containing it.

The atomic presentation and simultaneous decision remain explicit inputs.
The result does not identify name-code traces with the manuscript's copied
tuple pullbacks or prove density from internal closure. No external Boolean
profile is silently treated as a member of the ground model.
-/

namespace Boffa.GroundTruthSet

open MembershipLanguage ForcingSemantics GenericQuotient ForcingTruth
open GroundPoset ForcingTranslation

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}
variable {S : Poset E} {k : ℕ} {L : Language k} {params : Fin k → M}
variable {F : AtomicForcing (Condition S) Name} {nval : Name → M}

/-- The candidate name code is the newly prepended free variable. -/
def traceFormula {k n : ℕ} (L : Language k) (a : Formula (n + 1)) :
    Formula (k + n + 2) :=
  (L.translate a).rename bodyVars

theorem realize_traceFormula (R : Representation L E params F Subtype.val nval)
    (p : Condition S) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) (x : Name) :
    Realize E (traceFormula L a)
      (extend (nval x) (valuation params p.val (fun i => nval (env i)))) ↔
      Forces F p a (extend x env) := by
  simp only [traceFormula, realize_rename, valuation_bodyVars]
  simpa only [map_extend] using realize_translate R p a (extend x env)

/-- An actual ground subset of the bound whose membership, on represented
name codes, is exactly the positive forcing predicate at the fixed condition. -/
def IsTrace (F : AtomicForcing (Condition S) Name) (nval : Name → M)
    (p : Condition S) (A : M) {n : ℕ} (a : Formula (n + 1))
    (env : Fin n → Name) (Y : M) : Prop :=
  Subset E Y A ∧ ∀ x : Name,
    E (nval x) Y ↔ E (nval x) A ∧ Forces F p a (extend x env)

/-- The trace is produced by ground Separation from the actual compiled
forcing formula. Groundness of this set is a conclusion, not a callback. -/
theorem exists_trace (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (p : Condition S) (A : M) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) :
    ∃ Y : M, IsTrace F nval p A a env Y := by
  obtain ⟨Y, hY⟩ := hZF.separation (k + n + 1) (traceFormula L a)
    (valuation params p.val (fun i => nval (env i))) A
  refine ⟨Y, ?_, ?_⟩
  · intro x hx
    exact ((hY x).mp hx).1
  · intro x
    exact (hY (nval x)).trans
      (and_congr_right (fun _ => realize_traceFormula R p a env x))

/-- A single condition decides all the specified instances whose name codes
lie in the actual ground bound. -/
def Simultaneous (F : AtomicForcing (Condition S) Name) (nval : Name → M)
    (A : M) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (p : Condition S) : Prop :=
  ∀ x : Name, E (nval x) A → Decision F a (extend x env) p

/-- A decided instance has the truth value recorded in the constructed
trace in every actual ground generic containing the deciding condition. -/
theorem truth_iff_trace (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (p : Condition S) (A : M) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (Y : M) (hY : IsTrace F nval p A a env Y)
    (hdec : Simultaneous F nval A a env p)
    (G : Set (Condition S)) (hG : Generic S G) (hpG : p ∈ G)
    (x : Name) (hx : E (nval x) A) :
    Realize (relation F G hG.filter) a
      (fun i => nameClass F G hG.filter (extend x env i)) ↔ E (nval x) Y := by
  have hAdeq := GroundForcing.generic_adequate hZF R hG
  rcases hdec x hx with hpos | hneg
  · have htrue := ForcingTruth.sound F G hG.filter hAdeq a (extend x env) hpG hpos
    have hmem := (hY.2 x).mpr ⟨hx, hpos⟩
    exact ⟨fun _ => hmem, fun _ => htrue⟩
  · have hfalse := ForcingTruth.sound F G hG.filter hAdeq a.neg (extend x env) hpG hneg
    constructor
    · intro htrue
      exact False.elim (hfalse htrue)
    · intro hmem
      exact False.elim (forces_not_neg F a (extend x env) ((hY.2 x).mp hmem).2 hneg)

/-- One actual ground set records truth throughout every ground-generic
comparison quotient containing the simultaneously deciding condition. -/
theorem exists_uniform_ground_trace (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (p : Condition S) (A : M) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (hdec : Simultaneous F nval A a env p) :
    ∃ Y : M, IsTrace F nval p A a env Y ∧
      ∀ (G : Set (Condition S)) (hG : Generic S G), p ∈ G →
        ∀ x : Name, E (nval x) A →
          (Realize (relation F G hG.filter) a
            (fun i => nameClass F G hG.filter (extend x env i)) ↔ E (nval x) Y) := by
  obtain ⟨Y, hY⟩ := exists_trace hZF R p A a env
  exact ⟨Y, hY, fun G hG hpG x hx => truth_iff_trace hZF R p A a env Y hY hdec G hG hpG x hx⟩

/-- External countability supplies an actual ground-generic realization of
the uniform trace. The universal comparison statement is nonvacuous. -/
theorem exists_realized_ground_trace [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (p : Condition S) (A : M) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (hdec : Simultaneous F nval A a env p) :
    ∃ (Y : M) (G : Set (Condition S)) (_hG : Generic S G),
      p ∈ G ∧ IsTrace F nval p A a env Y ∧
      ∀ (H : Set (Condition S)) (hH : Generic S H), p ∈ H →
        ∀ x : Name, E (nval x) A →
          (Realize (relation F H hH.filter) a
            (fun i => nameClass F H hH.filter (extend x env i)) ↔ E (nval x) Y) := by
  obtain ⟨Y, hY, hUniform⟩ := exists_uniform_ground_trace hZF R p A a env hdec
  obtain ⟨G, hG, hpG⟩ := GroundPoset.exists_generic S p
  exact ⟨Y, G, hG, hpG, hY, hUniform⟩

/-- Parameters for simultaneous decision: condition, bound, fixed parameters,
and the old name environment. -/
def boundedValuation {M : Type u} {k n : ℕ} (params : Fin k → M) (p A : M)
    (env : Fin n → M) : Fin (k + n + 2) → M :=
  extend p (extend A (Fin.addCases params env))

def boundFreshVars {k n : ℕ} : Fin (k + 1) → Fin (k + n + 3) :=
  Fin.cases 0 (fun a => (Fin.castAdd n a).succ.succ.succ)

def boundBodyVars {k n : ℕ} : Fin (k + (n + 1) + 1) → Fin (k + n + 3) :=
  Fin.cases 1 (Fin.addCases (fun a => (Fin.castAdd n a).succ.succ.succ)
    (Fin.cases 0 (fun i => (Fin.natAdd k i).succ.succ.succ)))

@[simp]
theorem boundedValuation_freshVars {M : Type u} {k n : ℕ}
    (params : Fin k → M) (p A x : M) (env : Fin n → M) :
    (fun a => extend x (boundedValuation params p A env) (boundFreshVars a)) =
      extend x params := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a
  · rfl
  · simp [boundFreshVars, extend, boundedValuation]

@[simp]
theorem boundedValuation_bodyVars {M : Type u} {k n : ℕ}
    (params : Fin k → M) (p A x : M) (env : Fin n → M) :
    (fun a => extend x (boundedValuation params p A env) (boundBodyVars a)) =
      valuation params p (extend x env) := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a
  · rfl
  · refine Fin.addCases (fun a => ?_) (fun i => ?_) a
    · simp [boundBodyVars, boundedValuation, valuation, extend]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [boundBodyVars, boundedValuation, valuation, extend]
      · simp [boundBodyVars, boundedValuation, valuation, extend]

/-- A concrete standard formula for deciding every named instance whose
code belongs to the specified ground bound. -/
def simultaneousFormula {k n : ℕ} (L : Language k) (a : Formula (n + 1)) :
    Formula (k + n + 2) :=
  .all ((L.isName.rename boundFreshVars).implies
    ((Formula.member 0 2).implies ((L.decision a).rename boundBodyVars)))

theorem realize_simultaneousFormula (R : Representation L E params F Subtype.val nval)
    (p : Condition S) (A : M) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) :
    Realize E (simultaneousFormula L a)
      (boundedValuation params p.val A (fun i => nval (env i))) ↔
      Simultaneous F nval A a env p := by
  change (∀ x : M,
    Realize E (L.isName.rename boundFreshVars)
        (extend x (boundedValuation params p.val A (fun i => nval (env i)))) →
    E x A →
    Realize E ((L.decision a).rename boundBodyVars)
      (extend x (boundedValuation params p.val A (fun i => nval (env i))))) ↔ _
  simp only [realize_rename, boundedValuation_freshVars, boundedValuation_bodyVars]
  constructor
  · intro h x hx
    apply (realize_decision R p a (extend x env)).mp
    simpa only [map_extend] using h (nval x) ((R.name_iff _).mpr ⟨x, rfl⟩) hx
  · intro h x hx hBound
    obtain ⟨y, rfl⟩ := (R.name_iff x).mp hx
    simpa only [map_extend] using (realize_decision R p a (extend y env)).mpr (h y hBound)

/-- If the simultaneous predicate is dense on the actual ground poset,
every ground generic meets it. Its ground code is derived by Separation;
no additional meeting or ground-code premise is needed. -/
theorem generic_meets_simultaneous (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (A : M) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (hdense : Dense (Simultaneous F nval A a env))
    (G : Set (Condition S)) (hG : Generic S G) :
    ∃ p ∈ G, Simultaneous F nval A a env p := by
  let η : Fin (k + n + 1) → M :=
    extend A (Fin.addCases params (fun i => nval (env i)))
  refine hG.meets_definable hZF (simultaneousFormula L a) η
    (Simultaneous F nval A a env) ?_ hdense
  intro p
  exact (realize_simultaneousFormula R p A a env).symm

/-- For a prescribed original ground generic, density supplies one of its
conditions and an actual ground truth trace uniform in all comparison
generics through that condition. Density for the intended internal forcing
remains a substantive hypothesis of this component theorem. -/
theorem generic_has_uniform_ground_trace (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (A : M) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (hdense : Dense (Simultaneous F nval A a env))
    (G : Set (Condition S)) (hG : Generic S G) :
    ∃ p ∈ G, ∃ Y : M, IsTrace F nval p A a env Y ∧
      ∀ (H : Set (Condition S)) (hH : Generic S H), p ∈ H →
        ∀ x : Name, E (nval x) A →
          (Realize (relation F H hH.filter) a
            (fun i => nameClass F H hH.filter (extend x env i)) ↔ E (nval x) Y) := by
  obtain ⟨p, hpG, hdec⟩ := generic_meets_simultaneous hZF R A a env hdense G hG
  obtain ⟨Y, hY, hUniform⟩ := exists_uniform_ground_trace hZF R p A a env hdec
  exact ⟨p, hpG, Y, hY, hUniform⟩

end Boffa.GroundTruthSet
