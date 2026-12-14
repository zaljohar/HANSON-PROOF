import Boffa.GenericCopy
import Boffa.FiberPermutations
import Mathlib.Data.Countable.Defs

/-!
# Constructing filters meeting countably many dense requirements

For the actual small partial-bit conditions, a recursive descending sequence
meets any specified externally countable family of dense predicates. Its
closure toward weaker conditions is a nonempty directed filter containing
the prescribed initial condition. Neither regularity nor countability of
the condition poset is required.

The final theorem combines this construction with the proved fiber
displacement: a condition and a suitably transported image belong to one
constructed filter meeting the requirements. This supplies actual comparison
families, not a postulated generic-family existence principle.

These are external countability and filter theorems. Interpreting the
requirements as all dense sets coded in an arbitrary ground model, and
establishing forcing truth, remain separate tasks.
-/

namespace Boffa.CountableGeneric

universe u v
variable {Coord V K Xi : Type u} {Index : Type v} {κ : Cardinal.{u}}

/-- The usual forcing-filter direction: the family is closed toward weaker
conditions, and any two members have a common stronger member. -/
def IsFilterFamily (G : Set (SmallBits κ Coord)) : Prop :=
  G.Nonempty ∧ GenericCopy.DirectedFamily G ∧
    ∀ p ∈ G, ∀ q, Extends p.bits q.bits → q ∈ G

/-- The descending sequence chooses one stronger condition for each dense
requirement. Its first member is the supplied starting condition. -/
noncomputable def sequence (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n)) :
    ℕ → SmallBits κ Coord
  | 0 => p
  | n + 1 => Classical.choose (hdense n (sequence p D hdense n))

theorem sequence_zero (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n)) :
    sequence p D hdense 0 = p := rfl

theorem sequence_step (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n)) (n : ℕ) :
    Extends (sequence p D hdense (n + 1)).bits (sequence p D hdense n).bits ∧
      D n (sequence p D hdense (n + 1)) :=
  Classical.choose_spec (hdense n (sequence p D hdense n))

theorem sequence_extends (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n))
    {n m : ℕ} (hnm : n ≤ m) :
    Extends (sequence p D hdense m).bits (sequence p D hdense n).bits := by
  induction m, hnm using Nat.le_induction with
  | base => exact extends_refl _
  | succ m _ ih => exact extends_trans ih (sequence_step p D hdense m).1

/-- Closure of the constructed chain toward weaker forcing conditions. -/
noncomputable def family (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n)) :
    Set (SmallBits κ Coord) :=
  {q | ∃ n, Extends (sequence p D hdense n).bits q.bits}

theorem sequence_mem_family (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n)) (n : ℕ) :
    sequence p D hdense n ∈ family p D hdense := ⟨n, extends_refl _⟩

theorem initial_mem_family (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n)) :
    p ∈ family p D hdense := ⟨0, extends_refl _⟩

theorem family_filter (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n)) :
    IsFilterFamily (family p D hdense) := by
  refine ⟨⟨p, initial_mem_family p D hdense⟩, ?_, ?_⟩
  · rintro a ⟨n, hna⟩ b ⟨m, hmb⟩
    refine ⟨sequence p D hdense (max n m), sequence_mem_family p D hdense _, ?_, ?_⟩
    · exact extends_trans hna (sequence_extends p D hdense (le_max_left n m))
    · exact extends_trans hmb (sequence_extends p D hdense (le_max_right n m))
  · rintro a ⟨n, hna⟩ b hab
    exact ⟨n, extends_trans hab hna⟩

theorem family_meets (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n)) (n : ℕ) :
    ∃ q ∈ family p D hdense, D n q :=
  ⟨sequence p D hdense (n + 1), sequence_mem_family p D hdense _,
    (sequence_step p D hdense n).2⟩

/-- Rasiowa--Sikorski for a sequence of dense sets of the actual forcing.
No openness is required: an actual member lies in each dense predicate. -/
theorem exists_filter_meeting_nat (p : SmallBits κ Coord)
    (D : ℕ → SmallBits κ Coord → Prop) (hdense : ∀ n, SmallBits.Dense (D n)) :
    ∃ G : Set (SmallBits κ Coord), IsFilterFamily G ∧ p ∈ G ∧
      ∀ n, ∃ q ∈ G, D n q :=
  ⟨family p D hdense, family_filter p D hdense, initial_mem_family p D hdense,
    family_meets p D hdense⟩

/-- The requirements may have any externally countable index type, including
an empty type. Countability of the condition poset is not assumed. -/
theorem exists_filter_meeting [Countable Index] (p : SmallBits κ Coord)
    (D : Index → SmallBits κ Coord → Prop) (hdense : ∀ i, SmallBits.Dense (D i)) :
    ∃ G : Set (SmallBits κ Coord), IsFilterFamily G ∧ p ∈ G ∧
      ∀ i, ∃ q ∈ G, D i q := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Option Index)
  let E : ℕ → SmallBits κ Coord → Prop := fun n q =>
    match e n with
    | none => True
    | some i => D i q
  have hE : ∀ n, SmallBits.Dense (E n) := by
    intro n q
    cases hn : e n with
    | none => exact ⟨q, extends_refl _, by simp [E, hn]⟩
    | some i =>
      obtain ⟨r, hrq, hrD⟩ := hdense i q
      exact ⟨r, hrq, by simpa [E, hn] using hrD⟩
  obtain ⟨G, hG, hpG, hmeet⟩ := exists_filter_meeting_nat p E hE
  refine ⟨G, hG, hpG, ?_⟩
  intro i
  obtain ⟨n, hn⟩ := he (some i)
  obtain ⟨q, hq, hDq⟩ := hmeet n
  exact ⟨q, hq, by simpa [E, hn] using hDq⟩

/-- Any two compatible conditions can be placed in one actual filter that
meets a specified countable collection of dense requirements. -/
theorem exists_filter_of_common_extension [Countable Index]
    (p q r : SmallBits κ Coord)
    (hrp : Extends r.bits p.bits) (hrq : Extends r.bits q.bits)
    (D : Index → SmallBits κ Coord → Prop) (hdense : ∀ i, SmallBits.Dense (D i)) :
    ∃ G : Set (SmallBits κ Coord), IsFilterFamily G ∧ p ∈ G ∧ q ∈ G ∧
      ∀ i, ∃ s ∈ G, D i s := by
  obtain ⟨G, hG, hrG, hmeet⟩ := exists_filter_meeting r D hdense
  exact ⟨G, hG, hG.2.2 r hrG p hrp, hG.2.2 r hrG q hrq, hmeet⟩

/-- A common comparison filter exists for a condition and a fiber-permuted
image, with the fiber permutations themselves constructed by displacement.
The protected coordinate pairs and all their bit positions are fixed. -/
theorem exists_compatible_filter [Countable Index]
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hcarrier : κ ≤ Cardinal.mk K)
    (p : SmallBits κ ((V × K) × Xi)) (B : Set (V × K))
    (g : Equiv.Perm V) (hg : ∀ c ∈ B, g c.1 = c.1) (hB : Cardinal.mk B < κ)
    (D : Index → SmallBits κ ((V × K) × Xi) → Prop)
    (hdense : ∀ i, SmallBits.Dense (D i)) :
    ∃ (σ : V → Equiv.Perm K) (G : Set (SmallBits κ ((V × K) × Xi))),
      (∀ c : (V × K) × Xi, c.1 ∈ B → FiberPermutations.bitPerm g σ c = c) ∧
      IsFilterFamily G ∧ p ∈ G ∧
      SmallBits.permute (FiberPermutations.bitPerm g σ) p ∈ G ∧
      ∀ i, ∃ q ∈ G, D i q := by
  obtain ⟨σ, r, hfix, hrp, hrimage⟩ :=
    FiberPermutations.exists_compatible_bitPerm κ hκ hcarrier p B g hg hB
  obtain ⟨G, hG, hpG, himageG, hmeet⟩ :=
    exists_filter_of_common_extension p (SmallBits.permute (FiberPermutations.bitPerm g σ) p)
      r hrp hrimage D hdense
  exact ⟨σ, G, hfix, hG, hpG, himageG, hmeet⟩

end Boffa.CountableGeneric
