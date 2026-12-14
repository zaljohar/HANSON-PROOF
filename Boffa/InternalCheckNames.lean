import Boffa.InternalSetRecursion
import Boffa.InternalTransitiveClosure
import Boffa.InternalSetNames
import Boffa.GroundNameMap

/-!
# Actual ground check names

Fix a ground condition t. Internal set recursion constructs the graph
x ↦ {⟨check(y),t⟩ : y ∈ x} on each transitive ground domain. Agreement of
recursions makes these assignments independent of the chosen domain.
A single standard formula defines the resulting unique name code globally.
When t belongs to the condition set, the actual range of each recursion is
a hereditary closed family of names. No ambient rank recursion or internal
Choice is used. No assertion that t is a largest condition is needed for
this code construction; forcing its intended ground interpretation is a
separate atomic forcing theorem.
-/

namespace Boffa.InternalCheckNames

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalOrdinals InternalUnboundedFunctions
  InternalBoundedRecursion InternalRelationOperations InternalTransfiniteRecursion
  InternalSetNames InternalTransitiveClosure

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A check-name step uses the represented values of the members of x. -/
def CheckStep (E : M → M → Prop) (t x g τ : M) : Prop :=
  ∀ z : M, E z τ ↔ ∃ y : M, E y x ∧ ∃ ρ : M,
    Rel E g y ρ ∧ IsOrderedPair E z ρ t

/-- Slots `[z,x,g,t]`. -/
def checkMemberFormula : Formula 4 :=
  ((Formula.member 0 2).and
    (((relAt 4 1 0).and (orderedPairAt 2 0 5)).exists_)).exists_

@[simp] theorem realize_checkMemberFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E checkMemberFormula env ↔
      ∃ y : M, E y (env 1) ∧ ∃ ρ : M,
        Rel E (env 2) y ρ ∧ IsOrderedPair E (env 0) ρ (env 3) := by
  simp only [checkMemberFormula, realize_exists, realize_and, Realize,
    realize_relAt, realize_orderedPairAt]
  rfl

def checkMemberVars : Fin 4 → Fin 5 :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (fun _ => 4)))

/-- Slots `[x,g,τ,t]`, in the general recursion's step convention. -/
def checkStepFormula : Formula 4 :=
  .all ((Formula.member 0 3).iff (checkMemberFormula.rename checkMemberVars))

@[simp] theorem realize_checkStepFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E checkStepFormula env ↔ CheckStep E (env 3) (env 0) (env 1) (env 2) := by
  simp only [checkStepFormula, Realize, realize_iff, realize_rename,
    realize_checkMemberFormula, CheckStep]
  rfl

def checkStepAt {n : ℕ} (x g τ t : Fin n) : Formula n :=
  checkStepFormula.rename (Fin.cases x (Fin.cases g (Fin.cases τ (fun _ => t))))

@[simp] theorem realize_checkStepAt (E : M → M → Prop) {n : ℕ}
    (x g τ t : Fin n) (env : Fin n → M) :
    Realize E (checkStepAt x g τ t) env ↔
      CheckStep E (env t) (env x) (env g) (env τ) := by
  simp only [checkStepAt, realize_rename, realize_checkStepFormula]
  rfl

theorem checkStep_unique (hZF : ZFModel E) {t x g τ σ : M}
    (hτ : CheckStep E t x g τ) (hσ : CheckStep E t x g σ) : τ = σ :=
  hZF.extensionality τ σ (fun z => (hτ z).trans (hσ z).symm)

/-- The actual range of the history and the singleton of t give the next
name as an actual Cartesian product. -/
theorem exists_unique_checkStep (hZF : ZFModel E) (t : M) {x g : M}
    (hg : IsFunctionOn E g x) : ∃! τ : M, CheckStep E t x g τ := by
  obtain ⟨R, hR⟩ := exists_fullRange hZF hg
  let τ := product hZF R (singleton hZF t)
  have hτ : CheckStep E t x g τ := by
    intro z
    constructor
    · intro hz
      obtain ⟨ρ, hρR, p, hp, hzpair⟩ := (mem_product hZF z R _).mp hz
      have hp' := (mem_singleton hZF p t).mp hp
      subst p
      obtain ⟨y, hyρ⟩ := (hR ρ).mp hρR
      exact ⟨y, functionOn_typed hZF hg hyρ, ρ, hyρ,
        (isOrderedPair_iff hZF z ρ t).mpr hzpair⟩
    · rintro ⟨y, _, ρ, hyρ, hzpair⟩
      exact (mem_product hZF z R _).mpr ⟨ρ, (hR ρ).mpr ⟨y, hyρ⟩,
        t, (mem_singleton hZF t t).mpr rfl,
        (isOrderedPair_iff hZF z ρ t).mp hzpair⟩
  exact ⟨τ, hτ, fun σ hσ => checkStep_unique hZF hσ hτ⟩

theorem checkStep_restrict_iff (hZF : ZFModel E) (t x f τ : M) :
    CheckStep E t x (restrict hZF f x) τ ↔ CheckStep E t x f τ := by
  have heq : ∀ z : M,
      (∃ y : M, E y x ∧ ∃ ρ : M, Rel E (restrict hZF f x) y ρ ∧
        IsOrderedPair E z ρ t) ↔
      (∃ y : M, E y x ∧ ∃ ρ : M, Rel E f y ρ ∧ IsOrderedPair E z ρ t) := by
    intro z
    constructor
    · rintro ⟨y, hyx, ρ, hyρ, hp⟩
      exact ⟨y, hyx, ρ, ((rel_restrict hZF f x y ρ).mp hyρ).1, hp⟩
    · rintro ⟨y, hyx, ρ, hyρ, hp⟩
      exact ⟨y, hyx, ρ, (rel_restrict hZF f x y ρ).mpr ⟨hyρ, hyx⟩, hp⟩
  exact ⟨fun h z => (h z).trans (heq z),
    fun h z => (h z).trans (heq z).symm⟩

/-- The whole actual graph satisfies the check-name equation. -/
def IsAssignment (E : M → M → Prop) (t D f : M) : Prop :=
  IsFunctionOn E f D ∧ ∀ x : M, E x D → ∀ τ : M,
    Rel E f x τ → CheckStep E t x f τ

/-- Slots `[t,D,f]`. -/
def assignmentFormula : Formula 3 :=
  (functionOnAt 2 1).and
    (.all ((Formula.member 0 2).implies
      (.all ((relAt 4 1 0).implies (checkStepAt 1 4 0 2)))))

@[simp] theorem realize_assignmentFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E assignmentFormula env ↔ IsAssignment E (env 0) (env 1) (env 2) := by
  simp only [assignmentFormula, realize_and, realize_functionOnAt, Realize,
    realize_relAt, realize_checkStepAt, IsAssignment]
  rfl

def assignmentAt {n : ℕ} (t D f : Fin n) : Formula n :=
  assignmentFormula.rename (ternaryVars t D f)

@[simp] theorem realize_assignmentAt (E : M → M → Prop) {n : ℕ}
    (t D f : Fin n) (env : Fin n → M) :
    Realize E (assignmentAt t D f) env ↔ IsAssignment E (env t) (env D) (env f) := by
  simp only [assignmentAt, realize_rename, realize_assignmentFormula]
  rfl

theorem assignment_iff_recursion (hZF : ZFModel E) (t D f : M) :
    IsAssignment E t D f ↔
      IsRecursion E checkStepFormula (fun _ : Fin 1 => t) D f := by
  constructor
  · rintro ⟨hf, hstep⟩
    refine ⟨hf, (recurrence_iff_restrict hZF _ _ _ _).mpr ?_⟩
    intro x τ hx hxτ
    apply (realize_checkStepFormula E _).mpr
    exact (checkStep_restrict_iff hZF t x f τ).mpr (hstep x hx τ hxτ)
  · rintro ⟨hf, hrec⟩
    refine ⟨hf, ?_⟩
    intro x hx τ hxτ
    apply (checkStep_restrict_iff hZF t x f τ).mp
    exact (realize_checkStepFormula E _).mp
      ((recurrence_iff_restrict hZF _ _ _ _).mp hrec x τ hx hxτ)

theorem exists_unique_assignment (hZF : ZFModel E) (t : M) {D : M}
    (hD : Transitive E D) : ∃! f : M, IsAssignment E t D f := by
  have hstep : ∀ x : M, E x D → ∀ g : M, IsFunctionOn E g x →
      ∃! τ : M, Step E checkStepFormula (fun _ : Fin 1 => t) x g τ := by
    intro x _ g hg
    obtain ⟨τ, hτ, huniq⟩ := exists_unique_checkStep hZF t hg
    exact ⟨τ, (realize_checkStepFormula E _).mpr hτ,
      fun σ hσ => huniq σ ((realize_checkStepFormula E _).mp hσ)⟩
  obtain ⟨f, hf, huniq⟩ := InternalSetRecursion.exists_unique_recursion
    hZF hD checkStepFormula (fun _ : Fin 1 => t) hstep
  exact ⟨f, (assignment_iff_recursion hZF t D f).mpr hf,
    fun g hg => huniq g ((assignment_iff_recursion hZF t D g).mp hg)⟩

/-- Assignment values agree even when their transitive domains differ. -/
theorem assignments_agree (hZF : ZFModel E) {t D C f g : M}
    (hD : Transitive E D) (hC : Transitive E C)
    (hf : IsAssignment E t D f) (hg : IsAssignment E t C g) :
    ∀ x τ σ : M, Rel E f x τ → Rel E g x σ → τ = σ := by
  apply InternalSetRecursion.recursions_agree (D := binaryUnion hZF D C) hZF
    (φ := checkStepFormula) (params := fun _ : Fin 1 => t)
  · intro x _ h hh
    obtain ⟨τ, hτ, huniq⟩ := exists_unique_checkStep hZF t hh
    exact ⟨τ, (realize_checkStepFormula E _).mpr hτ,
      fun σ hσ => huniq σ ((realize_checkStepFormula E _).mp hσ)⟩
  · exact hD
  · exact fun x hx => (mem_binaryUnion hZF x D C).mpr (Or.inl hx)
  · exact hC
  · exact fun x hx => (mem_binaryUnion hZF x D C).mpr (Or.inr hx)
  · exact (assignment_iff_recursion hZF t D f).mp hf
  · exact (assignment_iff_recursion hZF t C g).mp hg

theorem assignment_restrict (hZF : ZFModel E) {t D C f : M}
    (hC : Transitive E C) (hCD : Subset E C D) (hf : IsAssignment E t D f) :
    IsAssignment E t C (restrict hZF f C) := by
  apply (assignment_iff_recursion hZF t C _).mpr
  exact InternalSetRecursion.recursion_restrict hZF hC hCD
    ((assignment_iff_recursion hZF t D f).mp hf)

/-- The check code has a witnessed actual recursion through the input. -/
def IsCheck (E : M → M → Prop) (t x τ : M) : Prop :=
  ∃ D f : M, Transitive E D ∧ IsAssignment E t D f ∧ Rel E f x τ

/-- Slots `[x,τ,t]`, suitable directly for functional Replacement. -/
def checkFormula : Formula 3 :=
  ((transitiveAt 1).and ((assignmentAt 4 1 0).and (relAt 0 2 3))).exists_.exists_

@[simp] theorem realize_checkFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E checkFormula env ↔ IsCheck E (env 2) (env 0) (env 1) := by
  simp only [checkFormula, realize_exists, realize_and, realize_transitiveAt,
    realize_assignmentAt, realize_relAt, IsCheck]
  rfl

def checkAt {n : ℕ} (x τ t : Fin n) : Formula n :=
  checkFormula.rename (ternaryVars x τ t)

@[simp] theorem realize_checkAt (E : M → M → Prop) {n : ℕ}
    (x τ t : Fin n) (env : Fin n → M) :
    Realize E (checkAt x τ t) env ↔ IsCheck E (env t) (env x) (env τ) := by
  simp only [checkAt, realize_rename, realize_checkFormula]
  rfl

theorem check_unique (hZF : ZFModel E) {t x τ σ : M}
    (hτ : IsCheck E t x τ) (hσ : IsCheck E t x σ) : τ = σ := by
  obtain ⟨D, f, hD, hf, hxτ⟩ := hτ
  obtain ⟨C, g, hC, hg, hxσ⟩ := hσ
  exact assignments_agree hZF hD hC hf hg x τ σ hxτ hxσ

theorem exists_unique_check (hZF : ZFModel E) (t x : M) :
    ∃! τ : M, IsCheck E t x τ := by
  let D := transitiveClosure hZF (singleton hZF x)
  have hD : Transitive E D := transitiveClosure_transitive hZF _
  obtain ⟨f, hf, _⟩ := exists_unique_assignment hZF t hD
  obtain ⟨τ, hxτ⟩ := hf.1.2.2 x (mem_transitiveClosure_singleton hZF x)
  exact ⟨τ, ⟨D, f, hD, hf, hxτ⟩,
    fun σ hσ => check_unique hZF hσ ⟨D, f, hD, hf, hxτ⟩⟩

noncomputable def check (hZF : ZFModel E) (t x : M) : M :=
  Classical.choose (exists_unique_check hZF t x)

theorem isCheck_check (hZF : ZFModel E) (t x : M) : IsCheck E t x (check hZF t x) :=
  (Classical.choose_spec (exists_unique_check hZF t x)).1

theorem isCheck_iff_eq (hZF : ZFModel E) (t x τ : M) :
    IsCheck E t x τ ↔ τ = check hZF t x :=
  ⟨fun h => check_unique hZF h (isCheck_check hZF t x),
    fun h => h.symm ▸ isCheck_check hZF t x⟩

theorem assignment_value_eq_check (hZF : ZFModel E) {t D f x τ : M}
    (hD : Transitive E D) (hf : IsAssignment E t D f) (hxτ : Rel E f x τ) :
    τ = check hZF t x :=
  (isCheck_iff_eq hZF t x τ).mp ⟨D, f, hD, hf, hxτ⟩

/-- The entire range of an actual check assignment is a closed name family. -/
theorem assignment_range_closedNames (hZF : ZFModel E) {P t D f : M}
    (ht : E t P) (hf : IsAssignment E t D f) :
    ClosedNames E P (fullRange hZF hf.1) := by
  intro τ hτ z hz
  obtain ⟨x, hxτ⟩ := (isRange_fullRange hZF hf.1 τ).mp hτ
  obtain ⟨y, _, ρ, hyρ, hpair⟩ :=
    (hf.2 x (functionOn_typed hZF hf.1 hxτ) τ hxτ z).mp hz
  exact ⟨ρ, (isRange_fullRange hZF hf.1 ρ).mpr ⟨y, hyρ⟩, t, ht, hpair⟩

theorem name_of_isCheck (hZF : ZFModel E) {P t x τ : M}
    (ht : E t P) (hτ : IsCheck E t x τ) : IsName E P τ := by
  obtain ⟨D, f, _, hf, hxτ⟩ := hτ
  exact ⟨fullRange hZF hf.1, (isRange_fullRange hZF hf.1 τ).mpr ⟨x, hxτ⟩,
    assignment_range_closedNames hZF ht hf⟩

theorem check_isName (hZF : ZFModel E) {P t : M} (ht : E t P) (x : M) :
    IsName E P (check hZF t x) := name_of_isCheck hZF ht (isCheck_check hZF t x)

/-- The global check map satisfies its intended actual membership equation. -/
theorem mem_check (hZF : ZFModel E) (t x z : M) :
    E z (check hZF t x) ↔ ∃ y : M, E y x ∧
      IsOrderedPair E z (check hZF t y) t := by
  obtain ⟨D, f, hD, hf, hxτ⟩ := isCheck_check hZF t x
  have hxD := functionOn_typed hZF hf.1 hxτ
  rw [hf.2 x hxD _ hxτ z]
  constructor
  · rintro ⟨y, hyx, ρ, hyρ, hpair⟩
    exact ⟨y, hyx, assignment_value_eq_check hZF hD hf hyρ ▸ hpair⟩
  · rintro ⟨y, hyx, hpair⟩
    obtain ⟨ρ, hyρ⟩ := hf.1.2.2 y (hD x hxD y hyx)
    have heq := assignment_value_eq_check hZF hD hf hyρ
    exact ⟨y, hyx, ρ, hyρ, heq.symm ▸ hpair⟩

theorem check_empty (hZF : ZFModel E) (t : M) :
    check hZF t (empty hZF) = empty hZF := by
  apply empty_unique hZF
  intro z hz
  obtain ⟨y, hy, _⟩ := (mem_check hZF t _ z).mp hz
  exact mem_empty hZF y hy

theorem check_pair (hZF : ZFModel E) (t x y : M) :
    check hZF t (pair hZF x y) =
      pair hZF (orderedPair hZF (check hZF t x) t)
        (orderedPair hZF (check hZF t y) t) := by
  apply hZF.extensionality
  intro z
  rw [mem_check hZF, mem_pair hZF]
  constructor
  · rintro ⟨w, hw, hp⟩
    rcases (mem_pair hZF w x y).mp hw with rfl | rfl
    · exact Or.inl ((isOrderedPair_iff hZF z _ t).mp hp)
    · exact Or.inr ((isOrderedPair_iff hZF z _ t).mp hp)
  · rintro (hp | hp)
    · exact ⟨x, (mem_pair hZF x x y).mpr (Or.inl rfl),
        (isOrderedPair_iff hZF z _ t).mpr hp⟩
    · exact ⟨y, (mem_pair hZF y x y).mpr (Or.inr rfl),
        (isOrderedPair_iff hZF z _ t).mpr hp⟩

/-- Slots `[x,D,f]`: sharing an output with x determines the input. -/
def localInjectiveFormula : Formula 3 :=
  .all ((Formula.member 0 2).implies
    (.all (((relAt 4 2 0).and (relAt 4 1 0)).implies (Formula.equal 2 1))))

@[simp] theorem realize_localInjectiveFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E localInjectiveFormula env ↔
      ∀ y : M, E y (env 1) → ∀ τ : M,
        Rel E (env 2) (env 0) τ ∧ Rel E (env 2) y τ → env 0 = y := by
  simp only [localInjectiveFormula, Realize, realize_and, realize_relAt]
  rfl

/-- Internal formula induction proves injectivity of each represented
assignment. All comparison inputs stay inside the actual transitive domain. -/
theorem assignment_injective (hZF : ZFModel E) {t D f : M}
    (hD : Transitive E D) (hf : IsAssignment E t D f) :
    ∀ x y τ : M, Rel E f x τ → Rel E f y τ → x = y := by
  have hlocal : ∀ x : M, E x D →
      Realize E localInjectiveFormula (extend x (params2 D f)) := by
    apply InternalInduction.transitive_bound_induction hZF D
      (fun x y hx hy => hD x hx y hy) localInjectiveFormula (params2 D f)
    intro x hx ih
    apply (realize_localInjectiveFormula E _).mpr
    intro y hy τ hxy
    change Rel E f x τ ∧ Rel E f y τ at hxy
    have hmatch : ∀ a : M, E a x → ∀ α : M, Rel E f a α →
        ∃ b : M, E b y ∧ Rel E f b α := by
      intro a hax α haα
      have hpair : E (orderedPair hZF α t) τ :=
        (hf.2 x hx τ hxy.1 _).mpr ⟨a, hax, α, haα,
          (isOrderedPair_iff hZF _ α t).mpr rfl⟩
      obtain ⟨b, hby, β, hbβ, heqpair⟩ := (hf.2 y hy τ hxy.2 _).mp hpair
      have heq := ((orderedPair_eq_iff hZF α t β t).mp
        ((isOrderedPair_iff hZF _ β t).mp heqpair)).1
      exact ⟨b, hby, heq.symm ▸ hbβ⟩
    have hmatch' : ∀ b : M, E b y → ∀ β : M, Rel E f b β →
        ∃ a : M, E a x ∧ Rel E f a β := by
      intro b hby β hbβ
      have hpair : E (orderedPair hZF β t) τ :=
        (hf.2 y hy τ hxy.2 _).mpr ⟨b, hby, β, hbβ,
          (isOrderedPair_iff hZF _ β t).mpr rfl⟩
      obtain ⟨a, hax, α, haα, heqpair⟩ := (hf.2 x hx τ hxy.1 _).mp hpair
      have heq := ((orderedPair_eq_iff hZF β t α t).mp
        ((isOrderedPair_iff hZF _ α t).mp heqpair)).1
      exact ⟨a, hax, heq.symm ▸ haα⟩
    apply hZF.extensionality
    intro a
    constructor
    · intro hax
      obtain ⟨α, haα⟩ := hf.1.2.2 a (hD x hx a hax)
      obtain ⟨b, hby, hbα⟩ := hmatch a hax α haα
      have hab := (realize_localInjectiveFormula E _).mp (ih a hax)
        b (hD y hy b hby) α ⟨haα, hbα⟩
      change a = b at hab
      exact hab.symm ▸ hby
    · intro hay
      obtain ⟨α, haα⟩ := hf.1.2.2 a (hD y hy a hay)
      obtain ⟨b, hbx, hbα⟩ := hmatch' a hay α haα
      have hba := (realize_localInjectiveFormula E _).mp (ih b hbx)
        a (hD y hy a hay) α ⟨hbα, haα⟩
      change b = a at hba
      exact hba ▸ hbx
  intro x y τ hxτ hyτ
  exact (realize_localInjectiveFormula E _).mp
    (hlocal x (functionOn_typed hZF hf.1 hxτ))
    y (functionOn_typed hZF hf.1 hyτ) τ ⟨hxτ, hyτ⟩

theorem check_injective (hZF : ZFModel E) (t : M) :
    Function.Injective (check hZF t) := by
  intro x y hxy
  let D := transitiveClosure hZF (pair hZF x y)
  have hD : Transitive E D := transitiveClosure_transitive hZF _
  have hxD : E x D := subset_transitiveClosure hZF _ x
    ((mem_pair hZF x x y).mpr (Or.inl rfl))
  have hyD : E y D := subset_transitiveClosure hZF _ y
    ((mem_pair hZF y x y).mpr (Or.inr rfl))
  obtain ⟨f, hf, _⟩ := exists_unique_assignment hZF t hD
  obtain ⟨τ, hxτ⟩ := hf.1.2.2 x hxD
  obtain ⟨σ, hyσ⟩ := hf.1.2.2 y hyD
  have heq : τ = σ := (assignment_value_eq_check hZF hD hf hxτ).trans
    (hxy.trans (assignment_value_eq_check hZF hD hf hyσ).symm)
  exact assignment_injective hZF hD hf x y τ hxτ (heq.symm ▸ hyσ)

theorem check_eq_check_iff (hZF : ZFModel E) (t x y : M) :
    check hZF t x = check hZF t y ↔ x = y :=
  ⟨fun h => check_injective hZF t h, fun h => congrArg (check hZF t) h⟩

theorem rel_check (hZF : ZFModel E) (t x ρ p : M) :
    Rel E (check hZF t x) ρ p ↔
      p = t ∧ ∃ y : M, E y x ∧ check hZF t y = ρ := by
  rw [rel_iff_mem_orderedPair hZF, mem_check hZF]
  constructor
  · rintro ⟨y, hyx, hp⟩
    have heq := (orderedPair_eq_iff hZF ρ p (check hZF t y) t).mp
      ((isOrderedPair_iff hZF _ _ t).mp hp)
    exact ⟨heq.2, y, hyx, heq.1.symm⟩
  · rintro ⟨hp, y, hyx, hρ⟩
    subst p
    exact ⟨y, hyx, (isOrderedPair_iff hZF _ _ t).mpr
      (congrArg (fun w => orderedPair hZF w t) hρ.symm)⟩

/-- Literal pair membership in a check code exactly records the original
membership. This is a statement about ground codes, before taking a generic
quotient or proving forcing truth. -/
theorem check_membership_iff (hZF : ZFModel E) (t x y : M) :
    Rel E (check hZF t x) (check hZF t y) t ↔ E y x := by
  rw [rel_check hZF]
  constructor
  · rintro ⟨_, z, hzx, hzy⟩
    exact check_injective hZF t hzy ▸ hzx
  · intro hyx
    exact ⟨rfl, y, hyx, rfl⟩

/-- The actual name subtype carries the proved ground check code. -/
noncomputable def name (hZF : ZFModel E) {P t : M} (ht : E t P) (x : M) : Name E P :=
  ⟨check hZF t x, check_isName hZF ht x⟩

/-- The generic pullback machinery's name-definition interface is discharged
for check names on every actual ground domain. -/
noncomputable def definableNames (hZF : ZFModel E) {P t : M} (ht : E t P) (D : M) :
    GroundNameMap.DefinableNames (fun τ : Name E P => τ.val)
      (fun x : GroundNameMap.Domain E D => name hZF ht x.val) where
  arity := 1
  graph := checkFormula
  params := fun _ => t
  graph_iff := by
    intro x τ
    exact (realize_checkFormula E _).trans (isCheck_iff_eq hZF t x.val τ)

end Boffa.InternalCheckNames
