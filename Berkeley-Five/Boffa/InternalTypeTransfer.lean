import Boffa.InternalGenericInvariance
import Boffa.InternalPowerShift
import Boffa.MembershipUltraproduct
import Mathlib.Tactic.FinCases

namespace Boffa.InternalGenericInvariance

open MembershipLanguage InternalFunctionFormulas InternalFullNameDecisions
  InternalChoice InternalCheckNames InternalCopiedGraph InternalNoNewSubsets
  InternalConstructibleClass InternalClassRelativization
  ForcingTranslation GenericQuotient MembershipUltraproduct

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E) (hc : Choice E) (I R B L : M)
local notation "F" => atomic hz hc I
local notation "P" => InternalManuscriptDecisions.forcing hz hc I
local notation "top" => topCondition hz hc I

/-- The eight fixed ground codes used by the forcing test. -/
noncomputable def testParameters : Fin 8 → M :=
  extend (top).val (extend (P).carrier (extend (orderGraph hz hc I)
    (extend (vertexSetName hz hc I).val (extend (copyName hz hc I).val
    (extend (checkName hz hc I R).val (extend (checkName hz hc I B).val
    (extend (checkName hz hc I L).val Fin.elim0)))))))

def translateVars : Fin 9 → Fin 10 :=
  extend 2 (extend 3 (extend 4 (extend 5 (extend 6 (extend 7 (extend 8 (extend 9
    (fun _ : Fin 1 => 0))))))))

/-- Slots are the old argument followed by the fixed ground codes.
The existentially quantified name must be the check name of the argument. -/
def groundTest (φ : Formula 2) : Formula 9 :=
  ((checkAt 1 0 2).and
    ((InternalSetNameRepresentation.language.translate (graphStatement (n := 1) φ)).rename
      translateVars)).exists_

theorem groundTest_spec (φ : Formula 2) (x : M) :
    Realize E (groundTest φ) (extend x (testParameters hz hc I R B L)) ↔
      ForcingSemantics.Forces F top (graphStatement (n := 1) φ)
        (names hz hc I R B L (fun _ : Fin 1 => x)) := by
  simp only [groundTest,realize_exists,realize_and,realize_checkAt,realize_rename]
  let t := (checkName hz hc I x).val
  have check_eq (z : M) :
      IsCheck E (top).val x z ↔ z = t := isCheck_iff_eq hz _ _ _
  change (∃ z, IsCheck E (top).val x z ∧ _) ↔ _
  rw [show (∃ z, IsCheck E (top).val x z ∧ Realize E
      (InternalSetNameRepresentation.language.translate (graphStatement (n := 1) φ))
      (fun i => extend z (extend x (testParameters hz hc I R B L)) (translateVars i))) ↔
      Realize E (InternalSetNameRepresentation.language.translate (graphStatement (n := 1) φ))
        (fun i => extend t (extend x (testParameters hz hc I R B L)) (translateVars i)) from by
        simp only [check_eq,exists_eq_left]]
  have env_eq :
      (fun i => extend t (extend x (testParameters hz hc I R B L)) (translateVars i)) =
        valuation (parameters hz hc I) (top).val
          (fun i => (names hz hc I R B L (fun _ : Fin 1 => x) i).val) := by
    funext i
    fin_cases i <;> rfl
  rw [env_eq]
  exact realize_translate (representation hz hc I) top _ _

/-- Quantify the first k slots of a formula, preserving its final slot. -/
def bindParams : (k : ℕ) → Formula (1+k) → Formula 1
  | 0, p => p
  | k+1, p => bindParams k p.exists_

def prefixed {k : ℕ} (a : Fin k → M) (x : M) : Fin (1+k) → M :=
  fun i => if hi : i.val < k then a ⟨i.val,hi⟩ else x

theorem prefixed_cons {k} (a : Fin k → M) (x y : M) :
    prefixed (extend y a) x = extend y (prefixed a x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [prefixed,extend]
  · by_cases h : j.val < k
    · have h' : j.succ.val < k+1 := Nat.succ_lt_succ h
      simp only [prefixed,dif_pos h',extend,Fin.cases_succ,dif_pos h]
      rfl
    · have h' : ¬ j.succ.val < k+1 := fun h' => h (Nat.lt_of_succ_lt_succ h')
      simp only [prefixed,dif_neg h',extend,Fin.cases_succ,dif_neg h]

theorem realize_bindParams {k} (p : Formula (1+k)) (x : M) :
    Realize E (bindParams k p) (fun _ => x) ↔
      ∃ v : Fin k → M, Realize E p (prefixed v x) := by
  induction k with
  | zero =>
    constructor
    · exact fun h => ⟨Fin.elim0,h⟩
    · exact fun ⟨_,h⟩ => h
  | succ k ih =>
    rw [bindParams,ih]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨y,hy⟩ := (realize_exists _ _).mp hv
      exact ⟨extend y v,(prefixed_cons v x y).symm ▸ hy⟩
    · rintro ⟨v,hv⟩
      let w := fun i : Fin k => v i.succ
      have h : extend (v 0) w = v := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      exact ⟨w,(realize_exists _ _).mpr ⟨v 0,by rw [← prefixed_cons,h]; exact hv⟩⟩

def shiftArgument {k : ℕ} : Fin (k+1) → Fin (1+k) :=
  Fin.cases (Fin.last k |>.cast (by omega)) (fun i : Fin k => ⟨i.val,by omega⟩)

def noParams {k} (definition : Formula k) (test : Formula (k+1)) : Formula 1 :=
  bindParams k ((definition.rename (fun i => ⟨i.val,by omega⟩)).and (test.rename shiftArgument))

theorem noParams_spec {k} (definition : Formula k) (test : Formula (k+1)) (x : M)
    (a : Fin k → M) (ha : ∀ b, Realize E definition b ↔ b = a) :
    Realize E (noParams definition test) (fun _ => x) ↔ Realize E test (extend x a) := by
  rw [noParams,realize_bindParams]
  have h1 (v : Fin k → M) : (fun i : Fin k => prefixed v x ⟨i.val,by omega⟩) = v := by
    funext i
    exact dif_pos i.isLt
  have h2 (v : Fin k → M) : (fun i => prefixed v x (shiftArgument i)) = extend x v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dif_neg (Nat.lt_irrefl k)
    · exact dif_pos j.isLt
  simp only [realize_and,realize_rename,h1,h2,ha,exists_eq_left]

variable (G : Set (Condition hz hc I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hz hc I) G)
local notation "EQ" => relation F G hG.filter
local notation "j" => embedding hz hc I G hG
local notation "A" => copiedGraph hz hc I G hG R B L
local notation "C" => InHierarchy EQ A

/-- The ground formula defines the truth value of a fixed test in every
generic quotient. A parameter-free definition of the forcing data discharges
all eight ground parameters at once. -/
theorem ground_definable [Countable M] (hB : IsRelation E B I L) (d : Formula 8)
    (hd : ∀ b, Realize E d b ↔ b = testParameters hz hc I R B L)
    (φ : Formula 2) (x : M) :
    Realize EQ φ (extend A (fun _ => j x)) ↔
      Realize E (noParams d (groundTest φ)) (fun _ => x) :=
  (top_forces_graph hz hc I R B L G hG hB φ (fun _ => x)).trans
    ((groundTest_spec hz hc I R B L φ x).symm.trans (noParams_spec d _ x _ hd).symm)

/-- Realize a binary formula at `[u,A]` inside the class with parameter `A`.
The two occurrences of the graph seed use the same variable. -/
def testOnHierarchy (φ : Formula 2) : Formula 2 :=
  (hierarchyFormula φ).rename (extend 0 (binaryVars 1 0))

theorem transfers_type [Countable M] (hB : IsRelation E B I L) (d : Formula 8)
    (hd : ∀ b, Realize E d b ↔ b = testParameters hz hc I R B L)
    {s t : M} (hs : C (j s)) (ht : C (j t))
    (h : Same E (fun _ : Fin 1 => s) (fun _ => t)) :
    Same (onClass EQ C)
      (ScottCardinals.pairEnv ⟨j s,hs⟩ ⟨A,seed_mem (InternalSetNameZF.manuscript_zfModel hz hc I G hG) A⟩)
      (ScottCardinals.pairEnv ⟨j t,ht⟩ ⟨A,seed_mem (InternalSetNameZF.manuscript_zfModel hz hc I G hG) A⟩) := by
  intro φ
  have step {x : M} (hx : C (j x)) :
      Realize (onClass EQ C) φ (ScottCardinals.pairEnv ⟨j x,hx⟩
        ⟨A,seed_mem (InternalSetNameZF.manuscript_zfModel hz hc I G hG) A⟩) ↔
      Realize E (noParams d (groundTest (testOnHierarchy φ))) (fun _ => x) := by
    rw [realize_subtype]
    refine (hierarchy_spec φ A _).symm.trans ?_
    refine Iff.trans ?_ (ground_definable hz hc I R B L G hG hB d hd (testOnHierarchy φ) x)
    rw [testOnHierarchy,realize_rename]
    have env_eq :
        (fun i => extend A (fun _ : Fin 1 => j x) (extend 0 (binaryVars 1 0) i)) =
          extend A (fun i : Fin 2 => (if i.val = 0 then j x else A)) := by
      funext i
      fin_cases i <;> rfl
    rw [env_eq]
    have env_eq' : (fun i => (ScottCardinals.pairEnv ⟨j x,hx⟩
        ⟨A,seed_mem (InternalSetNameZF.manuscript_zfModel hz hc I G hG) A⟩ i : Subtype C).val) =
        (fun i : Fin 2 => if i.val = 0 then j x else A) := by
      funext i
      fin_cases i <;> rfl
    rw [env_eq']
  exact (step hs).trans ((h _).trans (step ht).symm)

end Boffa.InternalGenericInvariance
