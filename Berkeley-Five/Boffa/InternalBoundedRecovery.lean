import Boffa.InternalBoundedAbsoluteness
import Boffa.InternalGraphReadout
import Boffa.InternalTermStandardDefinitions

/-!
# Bounded recovery of a unique row container

The members of the unique container of r in an actual vertex set V0 are
defined by a bounded formula. If there is no unique container, this formula
has empty extension. Its actual output agrees with the previously defined
total graph readout when V0 is the first projection of the graph code.

Bounded absoluteness proves the required stage-relative membership equation
inside a transitive hierarchy stage. The standard-definition bridge then
represents this output from represented V0 and r, provided both inputs
belong to the hierarchy. These hierarchy premises are explicit and cannot
be replaced by unrestricted assumptions about an arbitrary seed carrier.
-/

namespace Boffa.InternalBoundedRecovery

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalGraphReadout InternalBoundedAbsoluteness
  InternalFormulaCompilation InternalSatisfactionHierarchy InternalConstructibleClass
  InternalTermRepresentability InternalTermStandardDefinitions

universe u
variable {M : Type u} {E : M → M → Prop}

/-- There is exactly one member of V0 containing r, and it is v. -/
def UniqueIn (E : M → M → Prop) (V0 r v : M) : Prop :=
  E v V0 ∧ E r v ∧ ∀ w : M, E w V0 → E r w → w = v

/-- Membership in the unique container, with empty extension if none is unique. -/
def RecoveredMember (E : M → M → Prop) (V0 r z : M) : Prop :=
  ∃ v : M, UniqueIn E V0 r v ∧ E z v

/-- Free slots `[z,V0,r]`. The outer bounded binder gives `[v,z,V0,r]`;
the uniqueness binder gives `[w,v,z,V0,r]`. -/
def membersBoundedFormula : BoundedFormula 3 :=
  BoundedFormula.existsIn 1 ((BoundedFormula.member 3 0).and
    ((BoundedFormula.allIn 2 ((BoundedFormula.member 4 0).implies
      (BoundedFormula.equal 0 1))).and (BoundedFormula.member 1 0)))

def membersFormula : Formula 3 := membersBoundedFormula.toFormula

@[simp] theorem realize_membersFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E membersFormula env ↔ RecoveredMember E (env 1) (env 2) (env 0) := by
  simp only [membersFormula, membersBoundedFormula, realize_existsIn,
    BoundedFormula.toFormula_and, realize_and, realize_allIn,
    BoundedFormula.toFormula, Realize, RecoveredMember, UniqueIn, and_assoc]
  rfl

/-- The output relation is the full actual membership equation. -/
def IsRecovery (E : M → M → Prop) (V0 r X : M) : Prop :=
  ∀ z : M, E z X ↔ RecoveredMember E V0 r z

/-- Fixed first-order output relation, free slots `[V0,r,X]`. -/
def recoveryFormula : Formula 3 :=
  .all ((Formula.member 0 3).iff (membersFormula.rename (ternaryVars 0 1 2)))

@[simp] theorem realize_recoveryFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E recoveryFormula env ↔ IsRecovery E (env 0) (env 1) (env 2) := by
  simp only [recoveryFormula, Realize, realize_iff, realize_rename,
    realize_membersFormula, IsRecovery]
  rfl

theorem recoveredMember_iff_of_unique {V0 r v : M} (hv : UniqueIn E V0 r v) (z : M) :
    RecoveredMember E V0 r z ↔ E z v := by
  constructor
  · rintro ⟨w, hw, hzw⟩
    exact (hv.2.2 w hw.1 hw.2.1) ▸ hzw
  · exact fun hz => ⟨v, hv, hz⟩

theorem isRecovery_of_unique {V0 r v : M} (hv : UniqueIn E V0 r v) :
    IsRecovery E V0 r v := fun z => (recoveredMember_iff_of_unique hv z).symm

theorem isRecovery_of_none {V0 r X : M}
    (hnone : ¬ ∃ v : M, UniqueIn E V0 r v) (hX : IsEmpty E X) :
    IsRecovery E V0 r X := by
  intro z
  constructor
  · intro hz
    exact False.elim (hX z hz)
  · rintro ⟨v, hv, _⟩
    exact False.elim (hnone ⟨v, hv⟩)

theorem recovery_unique (hZF : ZFModel E) {V0 r X Y : M}
    (hX : IsRecovery E V0 r X) (hY : IsRecovery E V0 r Y) : X = Y :=
  hZF.extensionality X Y (fun z => (hX z).trans (hY z).symm)

/-- The exact extension is always an actual object: the unique container,
if one exists, and otherwise the actual empty set. -/
theorem exists_unique_recovery (hZF : ZFModel E) (V0 r : M) :
    ∃! X : M, IsRecovery E V0 r X := by
  classical
  by_cases hgood : ∃ v : M, UniqueIn E V0 r v
  · obtain ⟨v, hv⟩ := hgood
    exact ⟨v, isRecovery_of_unique hv,
      fun X hX => recovery_unique hZF hX (isRecovery_of_unique hv)⟩
  · have hX := isRecovery_of_none hgood (mem_empty hZF)
    exact ⟨empty hZF, hX, fun X hX' => recovery_unique hZF hX' hX⟩

theorem isRecovery_iff_unique_or_empty (hZF : ZFModel E) (V0 r X : M) :
    IsRecovery E V0 r X ↔ UniqueIn E V0 r X ∨
      ((¬ ∃ v : M, UniqueIn E V0 r v) ∧ IsEmpty E X) := by
  classical
  constructor
  · intro hX
    by_cases hgood : ∃ v : M, UniqueIn E V0 r v
    · obtain ⟨v, hv⟩ := hgood
      have heq := recovery_unique hZF hX (isRecovery_of_unique hv)
      exact Or.inl (heq.symm ▸ hv)
    · refine Or.inr ⟨hgood, ?_⟩
      intro z hz
      obtain ⟨v, hv, _⟩ := (hX z).mp hz
      exact hgood ⟨v, hv⟩
  · rintro (hv | ⟨hnone, hX⟩)
    · exact isRecovery_of_unique hv
    · exact isRecovery_of_none hnone hX

noncomputable def output (hZF : ZFModel E) (V0 r : M) : M :=
  Classical.choose (exists_unique_recovery hZF V0 r)

theorem output_spec (hZF : ZFModel E) (V0 r : M) :
    IsRecovery E V0 r (output hZF V0 r) :=
  (Classical.choose_spec (exists_unique_recovery hZF V0 r)).1

theorem mem_output (hZF : ZFModel E) (V0 r z : M) :
    E z (output hZF V0 r) ↔ RecoveredMember E V0 r z := output_spec hZF V0 r z

theorem output_eq_of_unique (hZF : ZFModel E) {V0 r v : M}
    (hv : UniqueIn E V0 r v) : output hZF V0 r = v :=
  recovery_unique hZF (output_spec hZF V0 r) (isRecovery_of_unique hv)

theorem output_default (hZF : ZFModel E) {V0 r : M}
    (hnone : ¬ ∃ v : M, UniqueIn E V0 r v) : output hZF V0 r = empty hZF :=
  recovery_unique hZF (output_spec hZF V0 r)
    (isRecovery_of_none hnone (mem_empty hZF))

theorem uniqueIn_project_iff (hZF : ZFModel E) (p r v : M) :
    UniqueIn E (project hZF false p) r v ↔ UniqueContainer E p r v := by
  constructor
  · intro hv
    refine ⟨(contains_iff hZF p r v).mpr ⟨hv.1, hv.2.1⟩, ?_⟩
    intro w hw
    have hw' := (contains_iff hZF p r w).mp hw
    exact hv.2.2 w hw'.1 hw'.2
  · intro hv
    have hv' := (contains_iff hZF p r v).mp hv.1
    refine ⟨hv'.1, hv'.2, ?_⟩
    intro w hw hrw
    exact hv.2 w ((contains_iff hZF p r w).mpr ⟨hw, hrw⟩)

theorem isRecovery_project_iff (hZF : ZFModel E) (p r X : M) :
    IsRecovery E (project hZF false p) r X ↔ Recover E p r X := by
  rw [isRecovery_iff_unique_or_empty hZF]
  simp only [uniqueIn_project_iff, Recover]

/-- Agreement with the existing total graph readout includes its invalid-input
empty fallback, rather than only the unique-container branch. -/
theorem output_project_eq_recover (hZF : ZFModel E) (p r : M) :
    output hZF (project hZF false p) r = recover hZF p r :=
  InternalGraphReadout.recover_unique hZF
    ((isRecovery_project_iff hZF p r _).mp (output_spec hZF _ r))
    (recover_spec hZF p r)

/-- The output lies below any transitive stage containing the vertex set.
Only V0 membership is needed for this subset statement. -/
theorem output_subset (hZF : ZFModel E) {V V0 r : M}
    (hV : Transitive E V) (hV0 : E V0 V) : Subset E (output hZF V0 r) V := by
  intro z hz
  obtain ⟨v, hv, hzv⟩ := (mem_output hZF V0 r z).mp hz
  exact hV v (hV V0 hV0 v hv.1) z hzv

/-- Bounded absoluteness for the membership formula, with every free value
in the supplied transitive stage. -/
theorem realizeWithin_members {V V0 r z : M}
    (hV : Transitive E V) (hV0 : E V0 V) (hr : E r V) (hz : E z V) :
    RealizeWithin E V membersFormula
      (extend z (extend V0 (extend r Fin.elim0))) ↔ RecoveredMember E V0 r z := by
  apply (realizeWithin_iff hV membersBoundedFormula
    (extend z (extend V0 (extend r Fin.elim0))) ?_).trans
    (realize_membersFormula E _)
  intro i
  exact Fin.cases hz
    (fun j => Fin.cases hV0 (fun k => Fin.cases hr (fun t => Fin.elim0 t) k) j) i

/-- The complete stage-relative definition has the exact actual output. -/
theorem mem_output_within (hZF : ZFModel E) {V V0 r : M}
    (hV : Transitive E V) (hV0 : E V0 V) (hr : E r V) (z : M) :
    E z (output hZF V0 r) ↔ E z V ∧
      RealizeWithin E V membersFormula (extend z (extend V0 (extend r Fin.elim0))) := by
  constructor
  · intro hz
    have hzV := output_subset hZF hV hV0 z hz
    exact ⟨hzV, (realizeWithin_members hV hV0 hr hzV).mpr
      ((mem_output hZF V0 r z).mp hz)⟩
  · rintro ⟨hzV, hz⟩
    exact (mem_output hZF V0 r z).mpr
      ((realizeWithin_members hV hV0 hr hzV).mp hz)

/-- The existing F instructions represent the bounded recovery output
inside a supplied actual stage containing the two represented inputs. -/
theorem represented_output_at_level (hZF : ZFModel E) {A B α V V0 r : M}
    (hV : IsLevel E A α V) (hV0 : E V0 V) (hr : E r V)
    (hrepV0 : Represented E A B V0) (hrepr : Represented E A B r) :
    Represented E A B (output hZF V0 r) := by
  let params : Fin 2 → M := extend V0 (extend r Fin.elim0)
  apply represented_standard_subset hZF hV membersFormula params
    (by
      intro i
      exact Fin.cases hV0 (fun j => Fin.cases hr (fun k => Fin.elim0 k) j) i)
    (by
      intro i
      exact Fin.cases hrepV0 (fun j => Fin.cases hrepr (fun k => Fin.elim0 k) j) i)
  intro z
  exact mem_output_within hZF (isLevel_transitive hZF hV) hV0 hr z

/-- A common actual hierarchy stage is obtained from the explicit hierarchy
membership of V0 and r. Representation alone for arbitrary B is not assumed
to put the inputs in the hierarchy. -/
theorem represented_output (hZF : ZFModel E) {A B V0 r : M}
    (hV0 : InHierarchy E A V0) (hr : InHierarchy E A r)
    (hrepV0 : Represented E A B V0) (hrepr : Represented E A B r) :
    Represented E A B (output hZF V0 r) := by
  obtain ⟨α, V, _, hV, hsub⟩ := exists_stage_bound hZF A (pair hZF V0 r) (by
    intro z hz
    rcases (mem_pair hZF z V0 r).mp hz with rfl | rfl
    · exact hV0
    · exact hr)
  exact represented_output_at_level hZF hV
    (hsub V0 ((mem_pair hZF V0 V0 r).mpr (Or.inl rfl)))
    (hsub r ((mem_pair hZF r V0 r).mpr (Or.inr rfl))) hrepV0 hrepr

/-- The previously defined graph readout is represented whenever its actual
vertex set and row argument are represented hierarchy members. -/
theorem represented_recover (hZF : ZFModel E) {A B p r : M}
    (hV0 : InHierarchy E A (project hZF false p)) (hr : InHierarchy E A r)
    (hrepV0 : Represented E A B (project hZF false p)) (hrepr : Represented E A B r) :
    Represented E A B (recover hZF p r) := by
  rw [← output_project_eq_recover hZF p r]
  exact represented_output hZF hV0 hr hrepV0 hrepr

end Boffa.InternalBoundedRecovery
