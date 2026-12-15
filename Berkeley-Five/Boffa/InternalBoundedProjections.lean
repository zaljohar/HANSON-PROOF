import Boffa.InternalBoundedSetReadouts
import Boffa.InternalGraphReadout
import Boffa.InternalTermStandardDefinitions

/-!
# Bounded membership definitions for total pair projections

Every candidate component is bounded by a member of the proposed pair.
The bounded Kuratowski recognizer then gives exact membership in the
already defined total projection, including its empty invalid-input
default. Transitivity supplies stage-relative absoluteness and the actual
output bound, so the existing standard-definition bridge represents both
projections without adding instructions or assuming ambient absoluteness.
-/

namespace Boffa.InternalBoundedProjections

open MembershipLanguage InternalSets InternalFunctionFormulas InternalOrdinals
  InternalFormulaCompilation InternalBoundedAbsoluteness InternalGraphReadout
  InternalSatisfactionHierarchy InternalConstructibleClass InternalTermRepresentability

universe u
variable {M : Type u} {E : M → M → Prop}

/-- All four witnesses are bounded by the proposed pair or one of its members. -/
def ProjectionMember (E : M → M → Prop) (right : Bool) (z p : M) : Prop :=
  ∃ u : M, E u p ∧ ∃ a : M, E a u ∧ ∃ v : M, E v p ∧
    ∃ b : M, E b v ∧ IsOrderedPair E p a b ∧ E z (if right then b else a)

/-- Slots `[z,p]`; the innermost context is `[b,v,a,u,z,p]`. -/
def projectionMember (right : Bool) : BoundedFormula 2 :=
  .existsIn 1 (.existsIn 0 (.existsIn 3 (.existsIn 0
    ((InternalBoundedSetReadouts.orderedPairAt 5 2 0).and
      (.member 4 (if right then 0 else 2))))))

@[simp] theorem realize_projectionMember_raw (E : M → M → Prop) (right : Bool)
    (env : Fin 2 → M) :
    Realize E (projectionMember right).toFormula env ↔
      ProjectionMember E right (env 0) (env 1) := by
  cases right <;>
    simp only [projectionMember, realize_existsIn, BoundedFormula.toFormula_and,
      realize_and, InternalBoundedSetReadouts.realize_orderedPairAt,
      BoundedFormula.toFormula, Realize, ProjectionMember, Bool.false_eq_true,
      ↓reduceIte] <;> rfl

theorem projectionMember_iff_mem (hZF : ZFModel E) (right : Bool) (z p : M) :
    ProjectionMember E right z p ↔ E z (project hZF right p) := by
  constructor
  · rintro ⟨u, _, a, _, v, _, b, _, hp, hz⟩
    rw [(isOrderedPair_iff hZF p a b).mp hp, project_orderedPair]
    exact hz
  · intro hz
    rcases project_spec hZF right p with ⟨a, b, hp, heq⟩ | ⟨_, hempty⟩
    · have hpEq := (isOrderedPair_iff hZF p a b).mp hp
      refine ⟨singleton hZF a, ?_, a, (mem_singleton hZF a a).mpr rfl,
        pair hZF a b, ?_, b, (mem_pair hZF b a b).mpr (Or.inr rfl), hp, ?_⟩
      · rw [hpEq]
        exact (mem_orderedPair hZF (singleton hZF a) a b).mpr (Or.inl rfl)
      · rw [hpEq]
        exact (mem_orderedPair hZF (pair hZF a b) a b).mpr (Or.inr rfl)
      · exact heq ▸ hz
    · exact False.elim (hempty z hz)

@[simp] theorem realize_projectionMember (hZF : ZFModel E) (right : Bool)
    (env : Fin 2 → M) :
    Realize E (projectionMember right).toFormula env ↔
      E (env 0) (project hZF right (env 1)) :=
  (realize_projectionMember_raw E right env).trans
    (projectionMember_iff_mem hZF right (env 0) (env 1))

def projectionMemberFormula (right : Bool) : Formula 2 :=
  (projectionMember right).toFormula

def projectionMemberAt {n : ℕ} (right : Bool) (z p : Fin n) : BoundedFormula n :=
  (projectionMember right).rename (binaryVars z p)

@[simp] theorem realize_projectionMemberAt (hZF : ZFModel E) {n : ℕ}
    (right : Bool) (z p : Fin n) (env : Fin n → M) :
    Realize E (projectionMemberAt right z p).toFormula env ↔
      E (env z) (project hZF right (env p)) := by
  simp only [projectionMemberAt, BoundedFormula.toFormula_rename, realize_rename]
  exact realize_projectionMember hZF right (fun i => env (binaryVars z p i))

theorem orderedPair_components_mem (hZF : ZFModel E) {V p a b : M}
    (hV : Transitive E V) (hp : E p V) (hpair : IsOrderedPair E p a b) :
    E a V ∧ E b V := by
  have habp : E (pair hZF a b) p := by
    rw [(isOrderedPair_iff hZF p a b).mp hpair]
    exact (mem_orderedPair hZF (pair hZF a b) a b).mpr (Or.inr rfl)
  have habV := hV p hp (pair hZF a b) habp
  exact ⟨hV _ habV a ((mem_pair hZF a a b).mpr (Or.inl rfl)),
    hV _ habV b ((mem_pair hZF b a b).mpr (Or.inr rfl))⟩

/-- A valid pair's projected value, not only its members, belongs to the stage. -/
theorem project_mem_of_transitive (hZF : ZFModel E) (right : Bool) {V p : M}
    (hV : Transitive E V) (hp : E p V) (hshape : HasPairShape E p) :
    E (project hZF right p) V := by
  obtain ⟨a, b, hpair⟩ := hshape
  have hab := orderedPair_components_mem hZF hV hp hpair
  rw [(isOrderedPair_iff hZF p a b).mp hpair, project_orderedPair]
  cases right
  · exact hab.1
  · exact hab.2

/-- The invalid projection is empty, so its subset bound needs no shape premise. -/
theorem project_subset (hZF : ZFModel E) (right : Bool) {V p : M}
    (hV : Transitive E V) (hp : E p V) : Subset E (project hZF right p) V := by
  intro z hz
  rcases project_spec hZF right p with ⟨a, b, hpair, _⟩ | ⟨_, hempty⟩
  · exact hV _ (project_mem_of_transitive hZF right hV hp ⟨a, b, hpair⟩) z hz
  · exact False.elim (hempty z hz)

theorem realizeWithin_projectionMember (hZF : ZFModel E) (right : Bool) {V : M}
    (hV : Transitive E V) (env : Fin 2 → M) (henv : ∀ i : Fin 2, E (env i) V) :
    RealizeWithin E V (projectionMember right).toFormula env ↔
      E (env 0) (project hZF right (env 1)) :=
  (realizeWithin_iff hV _ env henv).trans (realize_projectionMember hZF right env)

/-- The complete stage-relative membership equation required by compilation. -/
theorem projection_membership_within (hZF : ZFModel E) (right : Bool) {V p : M}
    (hV : Transitive E V) (hp : E p V) (z : M) :
    E z (project hZF right p) ↔ E z V ∧
      RealizeWithin E V (projectionMemberFormula right) (extend z (extend p Fin.elim0)) := by
  have habs : ∀ hz : E z V,
      RealizeWithin E V (projectionMemberFormula right) (extend z (extend p Fin.elim0)) ↔
        E z (project hZF right p) := by
    intro hz
    exact realizeWithin_projectionMember hZF right hV _
      (Fin.cases hz (Fin.cases hp (fun j => Fin.elim0 j)))
  constructor
  · intro hz
    have hzV := project_subset hZF right hV hp z hz
    exact ⟨hzV, (habs hzV).mpr hz⟩
  · rintro ⟨hzV, hz⟩
    exact (habs hzV).mp hz

/-- Nested projections remain in the hierarchy, with the empty default handled. -/
theorem project_inHierarchy (hZF : ZFModel E) {A p : M} {right : Bool}
    (hp : InHierarchy E A p) : InHierarchy E A (project hZF right p) := by
  classical
  by_cases hshape : HasPairShape E p
  · obtain ⟨α, V, hV, hpV⟩ := hp
    exact mem_of_level hV
      (project_mem_of_transitive hZF right (isLevel_transitive hZF hV) hpV hshape)
  · rw [project_invalid hZF right hshape]
    exact InternalConstructibleClass.empty_mem hZF A

/-- Projection is represented by an existing F instruction, using its actual stage. -/
theorem represented_project (hZF : ZFModel E) {A B p : M} {right : Bool}
    (hp : InHierarchy E A p) (hrp : Represented E A B p) :
    Represented E A B (project hZF right p) := by
  obtain ⟨α, V, hV, hpV⟩ := hp
  apply InternalTermStandardDefinitions.represented_standard_subset hZF hV
    (projectionMemberFormula right) (extend p Fin.elim0)
      (fun i => Fin.cases hpV (fun j => Fin.elim0 j) i)
      (fun i => Fin.cases hrp (fun j => Fin.elim0 j) i)
  exact projection_membership_within hZF right (isLevel_transitive hZF hV) hpV

end Boffa.InternalBoundedProjections
