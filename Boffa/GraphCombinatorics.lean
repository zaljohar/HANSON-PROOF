import Boffa.Obligations

/-!
# Color-index combinatorics for the graph in boffa-zfc.pdf, §2

The graph itself is NOT constructed here. These are the coordinate inequalities
which ensure that any vertex of index `v ≤ tail u` is color-compatible with
some index `w ≤ u`. This is an actual proof, not an assumed graph property.
-/

namespace Boffa

/-- Pointwise minimum of two strictly increasing sequences is strictly increasing. -/
theorem strict_pointwiseMin (u v : ℕ → ℕ)
    (hu : StrictSequence u) (hv : StrictSequence v) :
    StrictSequence (pointwiseMin u v) := by
  intro m n hmn
  have hum := hu hmn
  have hvm := hv hmn
  dsimp [pointwiseMin]
  omega

/-- The pointwise minimum is below the tail of either increasing argument. -/
theorem min_le_tail_left (u v : ℕ → ℕ)
    (hu : StrictSequence u) :
    pointwiseLE (pointwiseMin u v) (tail u) := by
  intro n
  exact (Boffa.min_le_left u v n).trans (le_tail u hu n)

theorem min_le_tail_right (u v : ℕ → ℕ)
    (hv : StrictSequence v) :
    pointwiseLE (pointwiseMin u v) (tail v) := by
  intro n
  exact (Boffa.min_le_right u v n).trans (le_tail v hv n)

/-- Key compatibility witness from p. 2 of the manuscript.
If `v ≤ tail u`, then `w := min u v` satisfies `w ≤ u` and
`Compatible w v`. -/
theorem compatible_min_witness (u v : ℕ → ℕ)
    (hu : StrictSequence u) (hv : StrictSequence v)
    (hvt : pointwiseLE v (tail u)) :
    let w := pointwiseMin u v
    StrictSequence w ∧ pointwiseLE w u ∧ Compatible w v := by
  dsimp
  refine ⟨strict_pointwiseMin u v hu hv, min_le_left u v, ?_⟩
  constructor
  · exact min_le_tail_right u v hv
  · intro n
    dsimp [tail, pointwiseMin]
    have h₁ : v n ≤ u (n + 1) := hvt n
    have h₂ : v n ≤ v (n + 1) := le_of_lt (hv (Nat.lt_succ_self n))
    exact le_min h₁ h₂

/-- Equivalent existential presentation used in the graph construction. -/
theorem exists_compatible_below (u v : ℕ → ℕ)
    (hu : StrictSequence u) (hv : StrictSequence v)
    (hvt : pointwiseLE v (tail u)) :
    ∃ w : ℕ → ℕ,
      StrictSequence w ∧ pointwiseLE w u ∧ Compatible w v := by
  exact ⟨pointwiseMin u v, compatible_min_witness u v hu hv hvt⟩

/-- Conversely, compatibility with an index below `u` forces `v ≤ tail u`.
Together with `exists_compatible_below`, this is the color-index half of the
possible-neighbor characterization in §2. -/
theorem compatible_below_implies_below_tail
    (u v w : ℕ → ℕ)
    (hwu : pointwiseLE w u) (hvw : Compatible v w) :
    pointwiseLE v (tail u) := by
  intro n
  exact (hvw.1 n).trans (hwu (n + 1))

/-- Exact characterization of eligible neighboring color indices. -/
theorem neighbor_index_iff (u v : ℕ → ℕ)
    (hu : StrictSequence u) (hv : StrictSequence v) :
    pointwiseLE v (tail u) ↔
      ∃ w : ℕ → ℕ,
        StrictSequence w ∧ pointwiseLE w u ∧ Compatible v w := by
  constructor
  · intro h
    obtain ⟨w, hw, hwu, hwv⟩ := exists_compatible_below u v hu hv h
    exact ⟨w, hw, hwu, hwv.2, hwv.1⟩
  · rintro ⟨w, -, hwu, hvw⟩
    exact compatible_below_implies_below_tail u v w hwu hvw

end Boffa
