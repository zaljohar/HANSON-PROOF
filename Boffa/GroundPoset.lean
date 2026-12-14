import Boffa.GeneralFilters

/-!
# Ground-coded dense sets and actual ground-generic filters

The membership structure is arbitrary. Its condition carrier is represented
by one ground object, and conditions are exactly that object's members. The
order is explicit semantic data on those members; a later forcing
presentation supplies its first-order definition. No external well-foundedness,
transitivity, regularity, or closure assumption is used here.

Every ground object can code a predicate on conditions through membership.
For an externally countable ground carrier, an actual filter meeting every
dense such predicate is constructed. Separation then proves that every
first-order definable dense predicate has a ground code and is met by every
such generic filter. Neither ground coding nor definable dense-set meeting is
accepted as a callback in that theorem.
-/

namespace Boffa.GroundPoset

open MembershipLanguage ForcingSemantics GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A ground object representing the condition carrier, together with the
preorder on its members. Smaller conditions are stronger. -/
structure Poset (E : M → M → Prop) where
  carrier : M
  below : M → M → Prop
  refl : ∀ {p : M}, E p carrier → below p p
  trans : ∀ {p q r : M}, E p carrier → E q carrier → E r carrier →
    below p q → below q r → below p r

/-- The actual external carrier of conditions represented in the ground
structure. It does not include arbitrary external partial functions. -/
abbrev Condition (S : Poset E) := {p : M // E p S.carrier}

instance (S : Poset E) : Preorder (Condition S) where
  le p q := S.below p.val q.val
  le_refl p := S.refl p.property
  le_trans p q r hpq hqr := S.trans p.property q.property r.property hpq hqr

theorem le_iff_below (S : Poset E) (p q : Condition S) :
    p ≤ q ↔ S.below p.val q.val := Iff.rfl

/-- A ground code is dense when its membership predicate is dense on the
represented conditions. Members outside the condition carrier are irrelevant. -/
def DenseCode (S : Poset E) (D : M) : Prop :=
  ∀ p : Condition S, ∃ q : Condition S, q ≤ p ∧ E q.val D

theorem denseCode_iff (S : Poset E) (D : M) :
    DenseCode S D ↔ Dense (fun p : Condition S => E p.val D) := Iff.rfl

/-- Ground genericity is meeting every dense predicate coded by a ground
object, together with the ordinary filter laws. -/
structure Generic (S : Poset E) (G : Set (Condition S)) : Prop where
  filter : OrderFilter G
  meets : ∀ D : M, DenseCode S D → ∃ p ∈ G, E p.val D

/-- Every starting condition belongs to an actually constructed generic
filter when the ground carrier is externally countable. The index enumerates
all ground-coded dense sets, including nonstandard ground codes. -/
theorem exists_generic [Countable M] (S : Poset E) (p : Condition S) :
    ∃ G : Set (Condition S), Generic S G ∧ p ∈ G := by
  let Index := {D : M // DenseCode S D}
  let family : Index → Condition S → Prop := fun D q => E q.val D.val
  have hdense : ∀ D : Index, Dense (family D) := fun D => D.property
  obtain ⟨G, hG, hpG, hmeet⟩ := GeneralFilters.exists_filter_meeting p family hdense
  refine ⟨G, ⟨hG, ?_⟩, hpG⟩
  intro D hD
  exact hmeet ⟨D, hD⟩

/-- Separation constructs the ground code of any specified definable
predicate on conditions. Its interpretation outside the carrier is also exact. -/
theorem exists_code_of_definable (hZF : ZFModel E) (S : Poset E)
    {n : ℕ} (φ : Formula (n + 1)) (params : Fin n → M)
    (d : Condition S → Prop)
    (hdef : ∀ p : Condition S, d p ↔ Realize E φ (extend p.val params)) :
    ∃ D : M,
      (∀ x : M, E x D ↔ E x S.carrier ∧ Realize E φ (extend x params)) ∧
      (∀ p : Condition S, E p.val D ↔ d p) := by
  obtain ⟨D, hD⟩ := hZF.separation n φ params S.carrier
  refine ⟨D, hD, ?_⟩
  intro p
  exact (hD p.val).trans (by simp only [p.property, true_and, hdef p])

/-- If the definable predicate is dense, its constructed ground code is
dense. No additional ground-coding hypothesis is used. -/
theorem exists_dense_code_of_definable (hZF : ZFModel E) (S : Poset E)
    {n : ℕ} (φ : Formula (n + 1)) (params : Fin n → M)
    (d : Condition S → Prop)
    (hdef : ∀ p : Condition S, d p ↔ Realize E φ (extend p.val params))
    (hdense : Dense d) :
    ∃ D : M, DenseCode S D ∧
      (∀ x : M, E x D ↔ E x S.carrier ∧ Realize E φ (extend x params)) ∧
      (∀ p : Condition S, E p.val D ↔ d p) := by
  obtain ⟨D, hD, hcode⟩ := exists_code_of_definable hZF S φ params d hdef
  refine ⟨D, ?_, hD, hcode⟩
  intro p
  obtain ⟨q, hqp, hq⟩ := hdense p
  exact ⟨q, hqp, (hcode q).mpr hq⟩

/-- Every ground-generic filter meets a definable dense predicate because
Separation has constructed its code inside the ground structure. -/
theorem Generic.meets_definable {S : Poset E} {G : Set (Condition S)}
    (hG : Generic S G) (hZF : ZFModel E)
    {n : ℕ} (φ : Formula (n + 1)) (params : Fin n → M)
    (d : Condition S → Prop)
    (hdef : ∀ p : Condition S, d p ↔ Realize E φ (extend p.val params))
    (hdense : Dense d) : ∃ p ∈ G, d p := by
  obtain ⟨D, hDense, _, hcode⟩ :=
    exists_dense_code_of_definable hZF S φ params d hdef hdense
  obtain ⟨p, hpG, hpD⟩ := hG.meets D hDense
  exact ⟨p, hpG, (hcode p).mp hpD⟩

end Boffa.GroundPoset
