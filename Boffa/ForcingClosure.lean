import Boffa.PermutationConditions
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Small compatible unions and closure of the partial-function forcing

The union of fewer than κ pairwise compatible conditions is constructed and
proved to remain a condition when κ is regular. The compatibility relation,
extension relation, and cardinal bound are all explicit. These are ambient
set-theoretic statements; interpretation inside the ground model and the
forcing truth theorem remain separate tasks.
-/

namespace Boffa

universe u
variable {Coord Index : Type u}

theorem extends_refl (p : PartialBits Coord) : Extends p p :=
  fun _ _ h => h

theorem extends_trans {p q r : PartialBits Coord}
    (hqp : Extends q p) (hrq : Extends r q) : Extends r p :=
  fun c b h => hrq c b (hqp c b h)

theorem agreeOnOverlap_of_common_extension {p q r : PartialBits Coord}
    (hrp : Extends r p) (hrq : Extends r q) : AgreeOnOverlap p q := by
  intro c b d hb hd
  exact Option.some.inj ((hrp c b hb).symm.trans (hrq c d hd))

/-- The actual union chooses an assigned bit when any condition assigns one.
Pairwise agreement is used in its extension theorem, not its definition. -/
noncomputable def unionBits (p : Index → PartialBits Coord) : PartialBits Coord := by
  classical
  exact fun c => if h : ∃ b, ∃ i, p i c = some b then some (Classical.choose h) else none

theorem unionBits_some_iff (p : Index → PartialBits Coord)
    (hagree : ∀ i j, AgreeOnOverlap (p i) (p j)) (c : Coord) (b : Bool) :
    unionBits p c = some b ↔ ∃ i, p i c = some b := by
  classical
  unfold unionBits
  by_cases h : ∃ d, ∃ i, p i c = some d
  · rw [dif_pos h]
    obtain ⟨i, hi⟩ := Classical.choose_spec h
    constructor
    · intro heq
      exact ⟨i, hi.trans (congrArg some (Option.some.inj heq))⟩
    · rintro ⟨j, hj⟩
      exact congrArg some (hagree i j c _ _ hi hj)
  · rw [dif_neg h]
    constructor
    · intro heq
      cases heq
    · rintro ⟨i, hi⟩
      exact (h ⟨b, i, hi⟩).elim

theorem bitDomain_unionBits (p : Index → PartialBits Coord) :
    bitDomain (unionBits p) = ⋃ i, bitDomain (p i) := by
  classical
  ext c
  change (∃ b, unionBits p c = some b) ↔ _
  unfold unionBits
  by_cases h : ∃ b, ∃ i, p i c = some b
  · rw [dif_pos h]
    constructor
    · intro _
      obtain ⟨b, i, hi⟩ := h
      exact Set.mem_iUnion.mpr ⟨i, b, hi⟩
    · intro _
      exact ⟨Classical.choose h, rfl⟩
  · rw [dif_neg h]
    constructor
    · rintro ⟨b, hb⟩
      cases hb
    · intro hc
      obtain ⟨i, b, hi⟩ := Set.mem_iUnion.mp hc
      exact (h ⟨b, i, hi⟩).elim

theorem unionBits_extends (p : Index → PartialBits Coord)
    (hagree : ∀ i j, AgreeOnOverlap (p i) (p j)) (i : Index) :
    Extends (unionBits p) (p i) := by
  intro c b h
  exact (unionBits_some_iff p hagree c b).mpr ⟨i, h⟩

theorem unionBits_least (p : Index → PartialBits Coord)
    (hagree : ∀ i j, AgreeOnOverlap (p i) (p j))
    (q : PartialBits Coord) (hq : ∀ i, Extends q (p i)) :
    Extends q (unionBits p) := by
  intro c b h
  obtain ⟨i, hi⟩ := (unionBits_some_iff p hagree c b).mp h
  exact hq i c b hi

namespace SmallBits

/-- A genuine small condition formed from a small family of small domains. -/
noncomputable def union {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : Index → SmallBits κ Coord) :
    SmallBits κ Coord where
  bits := unionBits (fun i => (p i).bits)
  small := by
    rw [bitDomain_unionBits]
    exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hIndex).mpr
      (fun i => (p i).small)

theorem union_extends {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : Index → SmallBits κ Coord)
    (hagree : ∀ i j, AgreeOnOverlap (p i).bits (p j).bits) (i : Index) :
    Extends (union hκ hIndex p).bits (p i).bits :=
  unionBits_extends _ hagree i

/-- Closure in a form stronger than descending-chain closure: any small
pairwise compatible family has a common extension of size less than κ. -/
theorem exists_extension_of_agreement {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : Index → SmallBits κ Coord)
    (hagree : ∀ i j, AgreeOnOverlap (p i).bits (p j).bits) :
    ∃ q : SmallBits κ Coord, ∀ i, Extends q.bits (p i).bits :=
  ⟨union hκ hIndex p, union_extends hκ hIndex p hagree⟩

theorem exists_extension_of_directed {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : Index → SmallBits κ Coord)
    (hdir : ∀ i j, ∃ k, Extends (p k).bits (p i).bits ∧
      Extends (p k).bits (p j).bits) :
    ∃ q : SmallBits κ Coord, ∀ i, Extends q.bits (p i).bits := by
  apply exists_extension_of_agreement hκ hIndex p
  intro i j
  obtain ⟨k, hki, hkj⟩ := hdir i j
  exact agreeOnOverlap_of_common_extension hki hkj

/-- Every descending chain indexed by a linear order of size less than κ
has a lower bound in the reverse-inclusion forcing order. -/
theorem closed_chain [LinearOrder Index] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : Index → SmallBits κ Coord)
    (hchain : ∀ i j, i ≤ j → Extends (p j).bits (p i).bits) :
    ∃ q : SmallBits κ Coord, ∀ i, Extends q.bits (p i).bits := by
  apply exists_extension_of_directed hκ hIndex p
  intro i j
  rcases le_total i j with hij | hji
  · exact ⟨j, hchain i j hij, extends_refl _⟩
  · exact ⟨i, extends_refl _, hchain j i hji⟩

end SmallBits
end Boffa
