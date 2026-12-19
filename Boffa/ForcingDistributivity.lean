import Boffa.ForcingClosure

/-!
# Meeting a small family of dense open sets

This proves the transfinite fusion argument for the actual small partial-bit
forcing. A well-founded recursive sequence of conditions is constructed;
its union meets any family of fewer than κ dense open sets. It is the
combinatorial decision argument used for short-sequence preservation. The
forcing relation and its interpretation in an arbitrary ground model are
not postulated or formalized by this module.
-/

namespace Boffa.SmallBits

universe u
variable {Coord Index : Type u} {κ : Cardinal.{u}}

/-- Density below every condition, in the reverse-inclusion forcing order. -/
def Dense (D : SmallBits κ Coord → Prop) : Prop :=
  ∀ p : SmallBits κ Coord, ∃ q : SmallBits κ Coord, Extends q.bits p.bits ∧ D q

/-- Openness means persistence under strengthening conditions. -/
def Open (D : SmallBits κ Coord → Prop) : Prop :=
  ∀ p q : SmallBits κ Coord, D p → Extends q.bits p.bits → D q

def withBase (p : SmallBits κ Coord) (f : Index → SmallBits κ Coord) :
    Option Index → SmallBits κ Coord
  | none => p
  | some i => f i

theorem option_small (hκ : κ.IsRegular) (hIndex : Cardinal.mk Index < κ) :
    Cardinal.mk (Option Index) < κ := by
  rw [Cardinal.mk_option]
  exact Cardinal.add_lt_of_lt hκ.aleph0_le hIndex
    (by simpa using hκ.nat_lt 1)

theorem withBase_agrees [LinearOrder Index]
    (p : SmallBits κ Coord) (f : Index → SmallBits κ Coord)
    (hbase : ∀ i, Extends (f i).bits p.bits)
    (hmono : ∀ i j, i ≤ j → Extends (f j).bits (f i).bits) :
    ∀ i j, AgreeOnOverlap (withBase p f i).bits (withBase p f j).bits := by
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact agreeOnOverlap_of_common_extension (extends_refl _) (extends_refl _)
    | some j => exact agreeOnOverlap_of_common_extension (hbase j) (extends_refl _)
  | some i =>
    cases j with
    | none => exact agreeOnOverlap_of_common_extension (extends_refl _) (hbase i)
    | some j =>
      rcases le_total i j with hij | hji
      · exact agreeOnOverlap_of_common_extension (hmono i j hij) (extends_refl _)
      · exact agreeOnOverlap_of_common_extension (extends_refl _) (hmono j i hji)

section WellOrdered

variable [LinearOrder Index] [WellFoundedLT Index]

omit [WellFoundedLT Index] in
theorem predecessor_small (hκ : κ.IsRegular) (hIndex : Cardinal.mk Index < κ)
    (i : Index) : Cardinal.mk (Option {j : Index // j < i}) < κ :=
  option_small hκ ((Cardinal.mk_subtype_le (fun j : Index => j < i)).trans_lt hIndex)

/-- The recursive lower bound is defined even before compatibility has been
proved. Regularity alone bounds its domain. Induction subsequently proves
that the preceding stages agree and hence that it extends each of them. -/
noncomputable def stageLower (hκ : κ.IsRegular) (hIndex : Cardinal.mk Index < κ)
    (p : SmallBits κ Coord) (i : Index)
    (previous : ∀ j, j < i → SmallBits κ Coord) : SmallBits κ Coord :=
  union hκ (predecessor_small hκ hIndex i)
    (withBase p (fun j : {j : Index // j < i} => previous j.val j.property))

noncomputable def fusionSequence (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : SmallBits κ Coord)
    (D : Index → SmallBits κ Coord → Prop) (hdense : ∀ i, Dense (D i)) :
    Index → SmallBits κ Coord :=
  wellFounded_lt.fix (fun i previous =>
    Classical.choose (hdense i (stageLower hκ hIndex p i previous)))

theorem fusionSequence_eq (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : SmallBits κ Coord)
    (D : Index → SmallBits κ Coord → Prop) (hdense : ∀ i, Dense (D i)) (i : Index) :
    fusionSequence hκ hIndex p D hdense i =
      Classical.choose (hdense i (stageLower hκ hIndex p i
        (fun j _ => fusionSequence hκ hIndex p D hdense j))) :=
  WellFounded.fix_eq _ _ _

theorem fusionSequence_step (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : SmallBits κ Coord)
    (D : Index → SmallBits κ Coord → Prop) (hdense : ∀ i, Dense (D i)) (i : Index) :
    Extends (fusionSequence hκ hIndex p D hdense i).bits
      (stageLower hκ hIndex p i (fun j _ => fusionSequence hκ hIndex p D hdense j)).bits ∧
    D i (fusionSequence hκ hIndex p D hdense i) := by
  rw [fusionSequence_eq hκ hIndex p D hdense i]
  exact Classical.choose_spec (hdense i _)

theorem fusionSequence_properties (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : SmallBits κ Coord)
    (D : Index → SmallBits κ Coord → Prop) (hdense : ∀ i, Dense (D i)) (i : Index) :
    Extends (fusionSequence hκ hIndex p D hdense i).bits p.bits ∧
    (∀ j, j < i → Extends (fusionSequence hκ hIndex p D hdense i).bits
      (fusionSequence hκ hIndex p D hdense j).bits) ∧
    D i (fusionSequence hκ hIndex p D hdense i) := by
  induction i using (wellFounded_lt (α := Index)).induction with
  | h i ih =>
    let f : {j : Index // j < i} → SmallBits κ Coord :=
      fun j => fusionSequence hκ hIndex p D hdense j.val
    have hbase : ∀ j, Extends (f j).bits p.bits :=
      fun j => (ih j.val j.property).1
    have hmono : ∀ j k, j ≤ k → Extends (f k).bits (f j).bits := by
      intro j k hjk
      rcases eq_or_lt_of_le hjk with heq | hlt
      · subst k
        exact extends_refl _
      · exact (ih k.val k.property).2.1 j.val hlt
    have hagree := withBase_agrees p f hbase hmono
    have hlower (j : Option {j : Index // j < i}) :=
      union_extends hκ (predecessor_small hκ hIndex i) (withBase p f) hagree j
    have hstep := fusionSequence_step hκ hIndex p D hdense i
    refine ⟨extends_trans (hlower none) hstep.1, ?_, hstep.2⟩
    intro j hj
    exact extends_trans (hlower (some ⟨j, hj⟩)) hstep.1

/-- A small well-ordered family of dense open sets has dense intersection. -/
theorem meets_dense_family_wellOrdered (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : SmallBits κ Coord)
    (D : Index → SmallBits κ Coord → Prop)
    (hdense : ∀ i, Dense (D i)) (hopen : ∀ i, Open (D i)) :
    ∃ q : SmallBits κ Coord, Extends q.bits p.bits ∧ ∀ i, D i q := by
  let f := fusionSequence hκ hIndex p D hdense
  have hprop := fusionSequence_properties hκ hIndex p D hdense
  have hbase : ∀ i, Extends (f i).bits p.bits := fun i => (hprop i).1
  have hmono : ∀ i j, i ≤ j → Extends (f j).bits (f i).bits := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · subst j
      exact extends_refl _
    · exact (hprop j).2.1 i hlt
  let q := union hκ (option_small hκ hIndex) (withBase p f)
  have hq (i : Option Index) := union_extends hκ (option_small hκ hIndex)
    (withBase p f) (withBase_agrees p f hbase hmono) i
  refine ⟨q, hq none, ?_⟩
  intro i
  exact hopen i (f i) q (hprop i).2.2 (hq (some i))

end WellOrdered

/-- The well-order is chosen using the ordinary well-ordering theorem, so
the final statement requires only the size bound on the index type. -/
theorem meets_dense_family (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : SmallBits κ Coord)
    (D : Index → SmallBits κ Coord → Prop)
    (hdense : ∀ i, Dense (D i)) (hopen : ∀ i, Open (D i)) :
    ∃ q : SmallBits κ Coord, Extends q.bits p.bits ∧ ∀ i, D i q := by
  obtain ⟨order, wf⟩ := exists_wellFoundedLT Index
  letI := order
  letI := wf
  exact meets_dense_family_wellOrdered hκ hIndex p D hdense hopen

/-- Simultaneously decide every member of a small family of tests. This
derives the common deciding condition and the whole value function from
individual dense decisions and persistence under strengthening. -/
theorem simultaneous_decision {Value : Type u} (hκ : κ.IsRegular)
    (hIndex : Cardinal.mk Index < κ) (p : SmallBits κ Coord)
    (Decides : SmallBits κ Coord → Index → Value → Prop)
    (hdense : ∀ i (q : SmallBits κ Coord), ∃ r : SmallBits κ Coord,
      Extends r.bits q.bits ∧ ∃ v, Decides r i v)
    (hpersist : ∀ i v (q r : SmallBits κ Coord),
      Decides q i v → Extends r.bits q.bits → Decides r i v) :
    ∃ (q : SmallBits κ Coord) (values : Index → Value),
      Extends q.bits p.bits ∧ ∀ i, Decides q i (values i) := by
  classical
  let D : Index → SmallBits κ Coord → Prop := fun i q => ∃ v, Decides q i v
  have hopen : ∀ i, Open (D i) := by
    rintro i q r ⟨v, hv⟩ hreq
    exact ⟨v, hpersist i v q r hv hreq⟩
  obtain ⟨q, hqp, hq⟩ := meets_dense_family hκ hIndex p D hdense hopen
  exact ⟨q, fun i => Classical.choose (hq i), hqp,
    fun i => Classical.choose_spec (hq i)⟩

end Boffa.SmallBits
