import Boffa.FormulaOperations
import Boffa.ForcingSemantics

/-!
# First-order definability of the recursive forcing relation

Given actual pure-membership formulas describing the condition domain, name
class, order, and two atomic forcing relations, this module constructs a
pure-membership formula for forcing every standard formula. Its semantic
correctness is proved by recursion. Domain and atomic correctness are the
explicit inputs; full forcing definability is not an assumed field.

The carrier of the interpreting membership structure is arbitrary. Neither
external well-foundedness nor omega-standardness is required. This does not
yet construct the manuscript's internal set-name and atomic definitions.
-/

namespace Boffa.ForcingTranslation

open MembershipLanguage ForcingSemantics

universe u v w

/-- Atomic defining formulas with a fixed finite parameter tuple. Arguments
precede those parameters: one for domains, two for order, three for atoms. -/
structure Language (k : ℕ) where
  isCondition : Formula (k + 1)
  isName : Formula (k + 1)
  below : Formula (k + 2)
  eqv : Formula (k + 3)
  member : Formula (k + 3)

/-- The compiled valuation has a condition, the fixed parameters, and names. -/
def valuation {M : Type u} {k n : ℕ} (params : Fin k → M) (p : M)
    (env : Fin n → M) : Fin (k + n + 1) → M :=
  extend p (Fin.addCases params env)

/-- Reuse two name variables and the current condition in an atomic formula. -/
def atomicVars {k n : ℕ} (i j : Fin n) : Fin (k + 3) → Fin (k + n + 1) :=
  Fin.cases 0 (Fin.cases (Fin.natAdd k i).succ
    (Fin.cases (Fin.natAdd k j).succ (fun a => (Fin.castAdd n a).succ)))

/-- The fresh bound object together with the old fixed parameters. -/
def freshVars {k n : ℕ} : Fin (k + 1) → Fin (k + n + 2) :=
  Fin.cases 0 (fun a => (Fin.castAdd n a).succ.succ)

/-- The fresh condition, the old condition, and the fixed parameters. -/
def belowVars {k n : ℕ} : Fin (k + 2) → Fin (k + n + 2) :=
  Fin.cases 0 (Fin.cases 1 (fun a => (Fin.castAdd n a).succ.succ))

/-- Replace the old condition by the freshly bound stronger one. -/
def strongerVars {k n : ℕ} : Fin (k + n + 1) → Fin (k + n + 2) :=
  Fin.cases 0 (fun a => a.succ.succ)

/-- Move a newly bound name from the front of the target valuation to the
front of its name block, retaining the old condition and parameters. -/
def bodyVars {k n : ℕ} : Fin (k + (n + 1) + 1) → Fin (k + n + 2) :=
  Fin.cases 1 (Fin.addCases (fun a => (Fin.castAdd n a).succ.succ)
    (Fin.cases 0 (fun i => (Fin.natAdd k i).succ.succ)))

@[simp]
theorem valuation_atomicVars {M : Type u} {k n : ℕ}
    (params : Fin k → M) (p : M) (env : Fin n → M) (i j : Fin n) :
    (fun a => valuation params p env (atomicVars i j a)) =
      extend p (extend (env i) (extend (env j) params)) := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun a => ?_) a
    · change Fin.addCases params env (Fin.natAdd k i) = env i
      simp
    · refine Fin.cases ?_ (fun a => ?_) a
      · change Fin.addCases params env (Fin.natAdd k j) = env j
        simp
      · simp [valuation, atomicVars, extend]

@[simp]
theorem valuation_freshVars {M : Type u} {k n : ℕ}
    (params : Fin k → M) (p x : M) (env : Fin n → M) :
    (fun a => extend x (valuation params p env) (freshVars a)) = extend x params := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a
  · rfl
  · simp [freshVars, extend, valuation]

@[simp]
theorem valuation_belowVars {M : Type u} {k n : ℕ}
    (params : Fin k → M) (p q : M) (env : Fin n → M) :
    (fun a => extend q (valuation params p env) (belowVars a)) =
      extend q (extend p params) := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun a => ?_) a
    · rfl
    · simp [belowVars, extend, valuation]

@[simp]
theorem valuation_strongerVars {M : Type u} {k n : ℕ}
    (params : Fin k → M) (p q : M) (env : Fin n → M) :
    (fun a => extend q (valuation params p env) (strongerVars a)) =
      valuation params q env := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> rfl

@[simp]
theorem valuation_bodyVars {M : Type u} {k n : ℕ}
    (params : Fin k → M) (p x : M) (env : Fin n → M) :
    (fun a => extend x (valuation params p env) (bodyVars a)) =
      valuation params p (extend x env) := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a
  · rfl
  · refine Fin.addCases (fun a => ?_) (fun i => ?_) a
    · simp [bodyVars, valuation, extend]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [bodyVars, valuation, extend]
      · simp [bodyVars, valuation, extend]

/-- Recursive syntax of forcing. Quantifiers are guarded by their correct
condition/name domain; atomic formulas receive the actual argument slots. -/
def Language.translate {k : ℕ} (L : Language k) :
    {n : ℕ} → Formula n → Formula (k + n + 1)
  | _, .falsum => .falsum
  | _, .equal i j => L.eqv.rename (atomicVars i j)
  | _, .member i j => L.member.rename (atomicVars i j)
  | _, .implies a b =>
      .all (((L.isCondition.rename freshVars).and (L.below.rename belowVars)).implies
        (((L.translate a).rename strongerVars).implies
          ((L.translate b).rename strongerVars)))
  | _, .all a =>
      .all ((L.isName.rename freshVars).implies ((L.translate a).rename bodyVars))

variable {M : Type u} {P : Type v} {Name : Type w} [Preorder P]
variable {k : ℕ}

/-- Only the domains, order, and atomic forcing relations are represented.
The full recursive translation theorem is proved below from these data. -/
structure Representation (L : Language k) (E : M → M → Prop)
    (params : Fin k → M) (F : AtomicForcing P Name)
    (pval : P → M) (nval : Name → M) : Prop where
  condition_iff : ∀ x, Realize E L.isCondition (extend x params) ↔ ∃ p, pval p = x
  name_iff : ∀ x, Realize E L.isName (extend x params) ↔ ∃ a, nval a = x
  below_iff : ∀ q p, Realize E L.below (extend (pval q) (extend (pval p) params)) ↔ q ≤ p
  eqv_iff : ∀ p a b,
    Realize E L.eqv (extend (pval p) (extend (nval a) (extend (nval b) params))) ↔
      F.eqv p a b
  member_iff : ∀ p a b,
    Realize E L.member (extend (pval p) (extend (nval a) (extend (nval b) params))) ↔
      F.member p a b

/-- Every recursively defined forcing assertion is expressed by the actual
compiled pure-membership formula, in the arbitrary interpreting structure. -/
theorem realize_translate {L : Language k} {E : M → M → Prop}
    {params : Fin k → M} {F : AtomicForcing P Name}
    {pval : P → M} {nval : Name → M}
    (R : Representation L E params F pval nval)
    (p : P) {n : ℕ} (a : Formula n) (env : Fin n → Name) :
    Realize E (L.translate a) (valuation params (pval p) (fun i => nval (env i))) ↔
      Forces F p a env := by
  induction a generalizing p with
  | falsum => exact Iff.rfl
  | equal i j =>
      simpa only [Language.translate, Forces, realize_rename, valuation_atomicVars] using
        R.eqv_iff p (env i) (env j)
  | member i j =>
      simpa only [Language.translate, Forces, realize_rename, valuation_atomicVars] using
        R.member_iff p (env i) (env j)
  | implies a b iha ihb =>
      simp only [Language.translate, Realize, realize_and, realize_rename,
        valuation_freshVars, valuation_belowVars, valuation_strongerVars]
      constructor
      · intro h q hqp hqa
        apply (ihb q env).mp
        apply h (pval q)
        · exact ⟨(R.condition_iff _).mpr ⟨q, rfl⟩, (R.below_iff q p).mpr hqp⟩
        · exact (iha q env).mpr hqa
      · intro h x hx hxa
        obtain ⟨q, rfl⟩ := (R.condition_iff x).mp hx.1
        apply (ihb q env).mpr
        apply h q ((R.below_iff q p).mp hx.2)
        exact (iha q env).mp hxa
  | all a ih =>
      simp only [Language.translate, Realize, realize_rename,
        valuation_freshVars, valuation_bodyVars]
      constructor
      · intro h x
        apply (ih p (extend x env)).mp
        simpa only [map_extend] using h (nval x) ((R.name_iff _).mpr ⟨x, rfl⟩)
      · intro h x hx
        obtain ⟨a, rfl⟩ := (R.name_iff x).mp hx
        simpa only [map_extend] using (ih p (extend a env)).mpr (h a)

/-- An actual formula defining the conditionwise decision predicate. -/
def Language.decision {k n : ℕ} (L : Language k) (a : Formula n) :
    Formula (k + n + 1) :=
  (L.translate a).or (L.translate a.neg)

/-- An actual formula for one named existential forcing witness. -/
def Language.namedExists {k n : ℕ} (L : Language k) (a : Formula (n + 1)) :
    Formula (k + n + 1) :=
  ((L.isName.rename freshVars).and ((L.translate a).rename bodyVars)).exists_

/-- An actual formula defining the universal-test predicate used for truth. -/
def Language.universalTest {k n : ℕ} (L : Language k) (a : Formula (n + 1)) :
    Formula (k + n + 1) :=
  (L.translate (.all a)).or (L.namedExists a.neg)

theorem realize_decision {L : Language k} {E : M → M → Prop}
    {params : Fin k → M} {F : AtomicForcing P Name}
    {pval : P → M} {nval : Name → M}
    (R : Representation L E params F pval nval)
    (p : P) {n : ℕ} (a : Formula n) (env : Fin n → Name) :
    Realize E (L.decision a) (valuation params (pval p) (fun i => nval (env i))) ↔
      Decision F a env p := by
  simp only [Language.decision, realize_or, realize_translate R, Decision]

theorem realize_namedExists {L : Language k} {E : M → M → Prop}
    {params : Fin k → M} {F : AtomicForcing P Name}
    {pval : P → M} {nval : Name → M}
    (R : Representation L E params F pval nval)
    (p : P) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) :
    Realize E (L.namedExists a) (valuation params (pval p) (fun i => nval (env i))) ↔
      ∃ x : Name, Forces F p a (extend x env) := by
  simp only [Language.namedExists, realize_exists, realize_and, realize_rename,
    valuation_freshVars, valuation_bodyVars]
  constructor
  · rintro ⟨x, hx, ha⟩
    obtain ⟨y, rfl⟩ := (R.name_iff x).mp hx
    refine ⟨y, ?_⟩
    apply (realize_translate R p a (extend y env)).mp
    simpa only [map_extend] using ha
  · rintro ⟨x, hx⟩
    refine ⟨nval x, (R.name_iff _).mpr ⟨x, rfl⟩, ?_⟩
    simpa only [map_extend] using (realize_translate R p a (extend x env)).mpr hx

theorem realize_universalTest {L : Language k} {E : M → M → Prop}
    {params : Fin k → M} {F : AtomicForcing P Name}
    {pval : P → M} {nval : Name → M}
    (R : Representation L E params F pval nval)
    (p : P) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) :
    Realize E (L.universalTest a) (valuation params (pval p) (fun i => nval (env i))) ↔
      UniversalTest F a env p := by
  simp only [Language.universalTest, realize_or, realize_translate R,
    realize_namedExists R, UniversalTest]

end Boffa.ForcingTranslation
