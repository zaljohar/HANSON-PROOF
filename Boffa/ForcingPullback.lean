import Boffa.ForcingFormulaOperations
import Boffa.ForcingSymmetry

/-!
# Pullback invariance from forcing symmetry and a common condition

A fixed standard evaluation formula may take arbitrary name parameters,
including parameters intended to represent internally nonstandard codes.
The concrete assertion formulas below describe membership or nonmembership
in every value satisfying that evaluator. If one condition forces existence
of an evaluation value and is compatible with its symmetry image, the two
descriptions can be compared at an actual stronger evaluation witness.

The argument uses the recursively defined forcing relation and its symmetry
theorem directly. It requires neither external well-foundedness of names,
countability, nor a generic filter. It does not construct the manuscript's
internal evaluator or its parameter action, and it does not claim external
finite support. The forcing descriptions, fixed parameters, copy action,
and compatibility remain explicit mathematical premises.
-/

namespace Boffa.ForcingPullback

open MembershipLanguage ForcingSemantics

universe u v w
variable {P : Type u} {Name : Type v} {I : Type w} [Preorder P]

/-- In a valuation `[z, copiedInput, parameters]`, keep the evaluation value
at zero and omit the copied input from the evaluator's parameter tuple. -/
def evaluatorVars {n : ℕ} : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i => i.succ.succ)

theorem evaluator_valuation {n : ℕ} (z x : Name) (env : Fin n → Name) :
    (fun i => extend z (extend x env) (evaluatorVars i)) = extend z env := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

/-- With valuation `[copiedInput, parameters]`, every evaluator value
contains that copied input. This is an actual standard formula. -/
def memberAssertion {n : ℕ} (eval : Formula (n + 1)) : Formula (n + 1) :=
  .all ((eval.rename evaluatorVars).implies (.member 1 0))

/-- The corresponding actual formula for nonmembership in every evaluator
value. Negation is applied to membership, not to evaluation existence. -/
def nonmemberAssertion {n : ℕ} (eval : Formula (n + 1)) : Formula (n + 1) :=
  .all ((eval.rename evaluatorVars).implies (Formula.member (n := n + 2) 1 0).neg)

/-- A condition forces the specified membership/nonmembership description
of all copied inputs, using the same evaluator and parameter tuple. -/
def Describes (F : AtomicForcing P Name) {n : ℕ} (eval : Formula (n + 1))
    (env : Fin n → Name) (copy : I → Name) (p : P) (Y : Set I) : Prop :=
  ∀ i, (i ∈ Y → Forces F p (memberAssertion eval) (extend (copy i) env)) ∧
    (i ∉ Y → Forces F p (nonmemberAssertion eval) (extend (copy i) env))

/-- A forced positive description applies at every stronger actual
evaluation witness. -/
theorem member_at_witness (F : AtomicForcing P Name) {n : ℕ}
    (eval : Formula (n + 1)) (env : Fin n → Name) (x z : Name) {p r : P}
    (h : Forces F p (memberAssertion eval) (extend x env)) (hrp : r ≤ p)
    (heval : Forces F r eval (extend z env)) : F.member r x z := by
  apply h z r hrp
  apply (forces_rename F eval evaluatorVars (extend z (extend x env))).mpr
  simpa only [evaluator_valuation] using heval

/-- A forced negative description refutes atomic membership at every
stronger actual evaluation witness. -/
theorem nonmember_at_witness (F : AtomicForcing P Name) {n : ℕ}
    (eval : Formula (n + 1)) (env : Fin n → Name) (x z : Name) {p r : P}
    (h : Forces F p (nonmemberAssertion eval) (extend x env)) (hrp : r ≤ p)
    (heval : Forces F r eval (extend z env)) : ¬ F.member r x z := by
  have hbody : Forces F r (eval.rename evaluatorVars) (extend z (extend x env)) := by
    apply (forces_rename F eval evaluatorVars (extend z (extend x env))).mpr
    simpa only [evaluator_valuation] using heval
  exact (h z r hrp hbody) r le_rfl

/-- The pointwise forced description identifies the pullback at an actual
stronger evaluation witness. -/
theorem describes_at_witness (F : AtomicForcing P Name) {n : ℕ}
    (eval : Formula (n + 1)) (env : Fin n → Name) (copy : I → Name)
    {p r : P} {Y : Set I} (h : Describes F eval env copy p Y)
    (hrp : r ≤ p) {z : Name} (heval : Forces F r eval (extend z env)) (i : I) :
    F.member r (copy i) z ↔ i ∈ Y := by
  classical
  constructor
  · intro hmem
    by_contra hi
    exact nonmember_at_witness F eval env (copy i) z ((h i).2 hi) hrp heval hmem
  · intro hi
    exact member_at_witness F eval env (copy i) z ((h i).1 hi) hrp heval

/-- Fixed evaluator parameters and the displayed copy action transport the
entire forced description. No presumed invariance of its output is used. -/
theorem describes_transport (F : AtomicForcing P Name) {n : ℕ}
    (eval : Formula (n + 1)) (env : Fin n → Name) (copy : I → Name)
    (s : ForcingSymmetry.Symmetry F) (g : I ≃ I)
    (henv : ∀ j, s.names (env j) = env j)
    (hcopy : ∀ i, s.names (copy i) = copy (g i))
    {p : P} {Y : Set I} (h : Describes F eval env copy p Y) :
    Describes F eval env (fun i => copy (g i)) (s.condition p) Y := by
  have he : (fun j => s.names (env j)) = env := funext henv
  intro i
  constructor
  · intro hi
    have ht := (ForcingSymmetry.forces_iff s p (memberAssertion eval)
      (extend (copy i) env)).mpr ((h i).1 hi)
    simpa only [map_extend, he, hcopy] using ht
  · intro hi
    have ht := (ForcingSymmetry.forces_iff s p (nonmemberAssertion eval)
      (extend (copy i) env)).mpr ((h i).2 hi)
    simpa only [map_extend, he, hcopy] using ht

/-- Compatibility and forced evaluation existence give a common actual
witness at which the original and transported descriptions agree. This
derives invariance rather than assuming an invariant evaluator name. -/
theorem invariant_of_compatible (F : AtomicForcing P Name) {n : ℕ}
    (eval : Formula (n + 1)) (env : Fin n → Name) (copy : I → Name)
    (s : ForcingSymmetry.Symmetry F) (g : I ≃ I)
    (henv : ∀ j, s.names (env j) = env j)
    (hcopy : ∀ i, s.names (copy i) = copy (g i))
    {p : P} {Y : Set I} (h : Describes F eval env copy p Y)
    (hexists : Forces F p eval.exists_ env)
    (hcompatible : ∃ q : P, q ≤ p ∧ q ≤ s.condition p) :
    ∀ i, i ∈ Y ↔ g i ∈ Y := by
  obtain ⟨q, hqp, hqsp⟩ := hcompatible
  obtain ⟨r, hrq, z, heval⟩ := (forces_exists_iff F eval env p).mp hexists q hqp
  have ht := describes_transport F eval env copy s g henv hcopy h
  intro i
  have hi := describes_at_witness F eval env (fun i => copy (g i)) ht
    (hrq.trans hqsp) heval i
  have hgi := describes_at_witness F eval env copy h (hrq.trans hqp) heval (g i)
  exact hi.symm.trans hgi

/-- The pointwise invariance also gives equality of the actual set image. -/
theorem image_eq_of_compatible (F : AtomicForcing P Name) {n : ℕ}
    (eval : Formula (n + 1)) (env : Fin n → Name) (copy : I → Name)
    (s : ForcingSymmetry.Symmetry F) (g : I ≃ I)
    (henv : ∀ j, s.names (env j) = env j)
    (hcopy : ∀ i, s.names (copy i) = copy (g i))
    {p : P} {Y : Set I} (h : Describes F eval env copy p Y)
    (hexists : Forces F p eval.exists_ env)
    (hcompatible : ∃ q : P, q ≤ p ∧ q ≤ s.condition p) :
    g '' Y = Y := by
  have hinv := invariant_of_compatible F eval env copy s g henv hcopy h hexists hcompatible
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (hinv j).mp hj
  · intro hi
    refine ⟨g.symm i, ?_, g.apply_symm_apply i⟩
    apply (hinv (g.symm i)).mpr
    simpa only [Equiv.apply_symm_apply] using hi

end Boffa.ForcingPullback
