import Boffa.InternalRelationOperations
import Boffa.InternalFunctionUpdates
import Boffa.InternalOrdinals

/-!
# Actual internally indexed unions of partial functions

The family is an actual ground function graph. Its range is constructed by
first-order Separation inside the actual carrier of partial functions, and
the ground Union axiom supplies the union graph. Exact relation and domain
lemmas connect this object to the indexed family. Pairwise agreement, or
directedness under graph inclusion, makes the union a partial function.

No external family is silently replaced by a ground set, and no smallness
or closure property is assumed or concluded in this module.
-/

namespace Boffa.InternalFunctionFamilies

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFunctionUpdates InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The actual range of the internally coded family. -/
noncomputable def familyValues (hZF : ZFModel E) (F A B : M) : M :=
  InternalRelationOperations.range hZF F (allPartialFunctions hZF A B)

/-- Union is applied to an actual ground range, not an external collection. -/
noncomputable def familyUnion (hZF : ZFModel E) (F A B : M) : M :=
  InternalSets.union hZF (familyValues hZF F A B)

theorem mem_familyValues (hZF : ZFModel E) {F I A B : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B)) (p : M) :
    E p (familyValues hZF F A B) ↔ ∃ i : M, E i I ∧ Rel E F i p :=
  mem_range_typed hZF hF.1.1 p

/-- Every value of the actual family has the asserted partial-function
property, derived from membership in the constructed carrier. -/
theorem value_partialFunction (hZF : ZFModel E) {F I A B i p : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hip : Rel E F i p) : IsPartialFunction E p A B :=
  (mem_allPartialFunctions hZF p A B).mp (rel_typed hZF hF.1.1 hip).2

theorem mem_familyUnion (hZF : ZFModel E) {F I A B : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B)) (z : M) :
    E z (familyUnion hZF F A B) ↔
      ∃ i : M, E i I ∧ ∃ p : M, Rel E F i p ∧ E z p := by
  rw [familyUnion, mem_union hZF]
  constructor
  · rintro ⟨p, hp, hzp⟩
    obtain ⟨i, hi, hip⟩ := (mem_familyValues hZF hF p).mp hp
    exact ⟨i, hi, p, hip, hzp⟩
  · rintro ⟨i, hi, p, hip, hzp⟩
    exact ⟨p, (mem_familyValues hZF hF p).mpr ⟨i, hi, hip⟩, hzp⟩

/-- The actual union graph has exactly the relation given by some member
of the actual internally indexed family. -/
theorem rel_familyUnion (hZF : ZFModel E) {F I A B : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B)) (x y : M) :
    Rel E (familyUnion hZF F A B) x y ↔
      ∃ i : M, E i I ∧ ∃ p : M, Rel E F i p ∧ Rel E p x y := by
  rw [rel_iff_mem_orderedPair hZF, mem_familyUnion hZF hF]
  constructor
  · rintro ⟨i, hi, p, hip, hxy⟩
    exact ⟨i, hi, p, hip, (rel_iff_mem_orderedPair hZF p x y).mpr hxy⟩
  · rintro ⟨i, hi, p, hip, hxy⟩
    exact ⟨i, hi, p, hip, (rel_iff_mem_orderedPair hZF p x y).mp hxy⟩

theorem familyUnion_relation (hZF : ZFModel E) {F I A B : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B)) :
    IsRelation E (familyUnion hZF F A B) A B := by
  intro z hz
  obtain ⟨i, _, p, hip, hzp⟩ := (mem_familyUnion hZF hF z).mp hz
  exact (value_partialFunction hZF hF hip).1 z hzp

theorem value_subset_familyUnion (hZF : ZFModel E) {F I A B i p : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hip : Rel E F i p) : Subset E p (familyUnion hZF F A B) := by
  intro z hz
  exact (mem_familyUnion hZF hF z).mpr
    ⟨i, (rel_typed hZF hF.1.1 hip).1, p, hip, hz⟩

theorem familyUnion_domain (hZF : ZFModel E) {F I A B : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B)) :
    IsDomain E (domain hZF (familyUnion hZF F A B) A) (familyUnion hZF F A B) :=
  isDomain_domain hZF (familyUnion_relation hZF hF)

theorem mem_familyUnion_domain (hZF : ZFModel E) {F I A B : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B)) (x : M) :
    E x (domain hZF (familyUnion hZF F A B) A) ↔
      ∃ i : M, E i I ∧ ∃ p : M, Rel E F i p ∧ ∃ y : M, Rel E p x y := by
  rw [familyUnion_domain hZF hF x]
  constructor
  · rintro ⟨y, hxy⟩
    obtain ⟨i, hi, p, hip, hpxy⟩ := (rel_familyUnion hZF hF x y).mp hxy
    exact ⟨i, hi, p, hip, y, hpxy⟩
  · rintro ⟨i, hi, p, hip, y, hpxy⟩
    exact ⟨y, (rel_familyUnion hZF hF x y).mpr ⟨i, hi, p, hip, hpxy⟩⟩

theorem value_domain_subset (hZF : ZFModel E) {F I A B i p : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hip : Rel E F i p) :
    Subset E (domain hZF p A) (domain hZF (familyUnion hZF F A B) A) := by
  intro x hx
  obtain ⟨_, y, hxy⟩ := (mem_domain hZF x p A).mp hx
  exact (mem_familyUnion_domain hZF hF x).mpr
    ⟨i, (rel_typed hZF hF.1.1 hip).1, p, hip, y, hxy⟩

/-- All family values agree wherever both assign an input. This property
is stated explicitly, independently of the existence of any union. -/
def CompatibleFamily (E : M → M → Prop) (F I : M) : Prop :=
  ∀ i j p q : M, E i I → E j I → Rel E F i p → Rel E F j q →
    ∀ x y z : M, Rel E p x y → Rel E q x z → y = z

theorem familyUnion_partialFunction (hZF : ZFModel E) {F I A B : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hcompatible : CompatibleFamily E F I) :
    IsPartialFunction E (familyUnion hZF F A B) A B := by
  refine ⟨familyUnion_relation hZF hF, ?_⟩
  intro x y z hxy hxz
  obtain ⟨i, hi, p, hip, hpxy⟩ := (rel_familyUnion hZF hF x y).mp hxy
  obtain ⟨j, hj, q, hjq, hqxz⟩ := (rel_familyUnion hZF hF x z).mp hxz
  exact hcompatible i j p q hi hj hip hjq x y z hpxy hqxz

/-- The empty internally indexed family is allowed: nonemptiness is not
needed for a partial-function union. -/
def DirectedFamily (E : M → M → Prop) (F I : M) : Prop :=
  ∀ i j p q : M, E i I → E j I → Rel E F i p → Rel E F j q →
    ∃ k : M, E k I ∧ ∃ r : M, Rel E F k r ∧ Subset E p r ∧ Subset E q r

theorem compatibleFamily_of_directed (hZF : ZFModel E) {F I A B : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hdirected : DirectedFamily E F I) : CompatibleFamily E F I := by
  intro i j p q hi hj hip hjq x y z hpxy hqxz
  obtain ⟨k, _, r, hkr, hpr, hqr⟩ := hdirected i j p q hi hj hip hjq
  exact (value_partialFunction hZF hF hkr).2 x y z
    (rel_mono hpr hpxy) (rel_mono hqr hqxz)

theorem familyUnion_partialFunction_of_directed (hZF : ZFModel E) {F I A B : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hdirected : DirectedFamily E F I) :
    IsPartialFunction E (familyUnion hZF F A B) A B :=
  familyUnion_partialFunction hZF hF (compatibleFamily_of_directed hZF hF hdirected)

/-- Increasing means that later ordinal-indexed graphs extend earlier
ones by actual internal inclusion. -/
def IncreasingFamily (E : M → M → Prop) (F I : M) : Prop :=
  ∀ i j p q : M, E i I → E j I → E i j → Rel E F i p → Rel E F j q →
    Subset E p q

theorem directedFamily_of_increasing {F I A B : M} (hZF : ZFModel E)
    (hI : IsOrdinal E I)
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hincreasing : IncreasingFamily E F I) : DirectedFamily E F I := by
  intro i j p q hi hj hip hjq
  rcases hI.2.2 i hi j hj with hij | hij | hji
  · exact ⟨j, hj, q, hjq, hincreasing i j p q hi hj hij hip hjq, fun _ hz => hz⟩
  · subst j
    have hpq := hF.1.2 i p q hip hjq
    subst q
    exact ⟨i, hi, p, hip, (fun _ hz => hz), fun _ hz => hz⟩
  · exact ⟨i, hi, p, hip, (fun _ hz => hz), hincreasing j i q p hj hi hji hjq hip⟩

theorem familyUnion_partialFunction_of_increasing (hZF : ZFModel E) {F I A B : M}
    (hI : IsOrdinal E I)
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hincreasing : IncreasingFamily E F I) :
    IsPartialFunction E (familyUnion hZF F A B) A B :=
  familyUnion_partialFunction_of_directed hZF hF
    (directedFamily_of_increasing hZF hI hF hincreasing)

end Boffa.InternalFunctionFamilies
