import Boffa.ForcingDistributivity

/-!
# Dense coordinate decisions and separation of generic rows

The dense sets used to make the copied vertices pure and disjoint are proved
dense for the actual small partial-bit conditions. No separation property is
postulated as a property of the forcing. Generic-filter semantics is handled
separately from these combinatorial statements.
-/

namespace Boffa.SmallBits

universe u
variable {Coord Row Xi : Type u} {κ : Cardinal.{u}}

theorem bitDomain_update [DecidableEq Coord] (p : PartialBits Coord) (c : Coord) (b : Bool) :
    bitDomain (Function.update p c (some b)) = bitDomain p ∪ {c} := by
  classical
  ext x
  by_cases h : x = c
  · subst x
    simp [bitDomain]
  · simp [bitDomain, Function.update_of_ne h, h]

/-- Assign a specified value; the resulting domain remains small. -/
noncomputable def assign (hκ : Cardinal.aleph0 ≤ κ) (p : SmallBits κ Coord)
    (c : Coord) (b : Bool) : SmallBits κ Coord := by
  classical
  exact ⟨Function.update p.bits c (some b), by
    rw [bitDomain_update]
    apply (Cardinal.mk_union_le _ _).trans_lt
    apply Cardinal.add_lt_of_lt hκ p.small
    simpa using (Cardinal.natCast_lt_aleph0 (n := 1)).trans_le hκ⟩

theorem assign_at (hκ : Cardinal.aleph0 ≤ κ) (p : SmallBits κ Coord)
    (c : Coord) (b : Bool) : (assign hκ p c b).bits c = some b := by
  classical
  simp [assign]

theorem assign_elsewhere (hκ : Cardinal.aleph0 ≤ κ) (p : SmallBits κ Coord)
    (c x : Coord) (b : Bool) (h : x ≠ c) :
    (assign hκ p c b).bits x = p.bits x := by
  classical
  simp [assign, Function.update_of_ne h]

theorem assign_fresh_extends (hκ : Cardinal.aleph0 ≤ κ)
    (p : SmallBits κ Coord) (c : Coord) (b : Bool) (hfresh : c ∉ bitDomain p.bits) :
    Extends (assign hκ p c b).bits p.bits := by
  classical
  intro x d hx
  have hxc : x ≠ c := by
    rintro rfl
    exact hfresh ⟨d, hx⟩
  simpa [assign_elsewhere hκ p c x b hxc] using hx

/-- Each coordinate is decided on a dense set of conditions. -/
theorem coordinate_decision_dense (hκ : Cardinal.aleph0 ≤ κ) (c : Coord) :
    Dense (fun p : SmallBits κ Coord => ∃ b, p.bits c = some b) := by
  classical
  intro p
  by_cases h : c ∈ bitDomain p.bits
  · exact ⟨p, extends_refl _, h⟩
  · exact ⟨assign hκ p c false, assign_fresh_extends hκ p c false h,
      false, assign_at hκ p c false⟩

/-- Fewer than κ used bit indices leave a fresh bit index when the carrier
has at least κ elements. This avoids every used row simultaneously. -/
theorem exists_fresh_index (hcarrier : κ ≤ Cardinal.mk Xi)
    (p : SmallBits κ (Row × Xi)) :
    ∃ ξ : Xi, ∀ x : Row, (x, ξ) ∉ bitDomain p.bits := by
  classical
  let used : Set Xi := Prod.snd '' bitDomain p.bits
  have hsmall : Cardinal.mk used < κ := Cardinal.mk_image_le.trans_lt p.small
  have hnot : used ≠ Set.univ := by
    intro heq
    have hbad : Cardinal.mk Xi < κ := by simpa [heq] using hsmall
    exact (not_lt_of_ge hcarrier) hbad
  have hex : ∃ ξ, ξ ∉ used := by
    by_contra h
    apply hnot
    apply Set.eq_univ_of_forall
    intro ξ
    by_contra hξ
    exact h ⟨ξ, hξ⟩
  obtain ⟨ξ, hξ⟩ := hex
  refine ⟨ξ, ?_⟩
  intro x hx
  exact hξ ⟨(x, ξ), hx, rfl⟩

/-- Two distinct rows can be forced to disagree at a fresh position.
The same bit index is used, with explicit values false and true. -/
theorem row_separation_dense (hκ : Cardinal.aleph0 ≤ κ)
    (hcarrier : κ ≤ Cardinal.mk Xi) (a b : Row) (hne : a ≠ b) :
    Dense (fun p : SmallBits κ (Row × Xi) =>
      ∃ ξ, p.bits (a, ξ) = some false ∧ p.bits (b, ξ) = some true) := by
  classical
  intro p
  obtain ⟨ξ, hξ⟩ := exists_fresh_index hcarrier p
  let q := assign hκ p (a, ξ) false
  have hqp : Extends q.bits p.bits := assign_fresh_extends hκ p (a, ξ) false (hξ a)
  have hba : (b, ξ) ≠ (a, ξ) := fun h => hne (congrArg Prod.fst h).symm
  have hqfresh : (b, ξ) ∉ bitDomain q.bits := by
    rintro ⟨v, hv⟩
    have hpv : p.bits (b, ξ) = some v := by
      simpa only [q, assign_elsewhere hκ p (a, ξ) (b, ξ) false hba] using hv
    exact hξ b ⟨v, hpv⟩
  let r := assign hκ q (b, ξ) true
  have hrq : Extends r.bits q.bits := assign_fresh_extends hκ q (b, ξ) true hqfresh
  refine ⟨r, extends_trans hqp hrq, ξ, ?_, ?_⟩
  · exact hrq (a, ξ) false (assign_at hκ p (a, ξ) false)
  · exact assign_at hκ q (b, ξ) true

end Boffa.SmallBits
