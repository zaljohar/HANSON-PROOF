import Boffa.SmallBitsOrder
import Boffa.TruthGeneric

/-!
# Uniform local truth for small families of formulas

Regularity and the actual partial-bit closure construct a single condition
deciding every formula in a family of cardinality below κ. The generic
quotient truth theorem then gives one fixed Boolean profile throughout all
adequate comparison filters containing that condition. The profile and
determining condition are constructed, not supplied as hypotheses.

For a given adequate filter, meeting the proved dense simultaneous-decision
predicate gives such a condition inside that filter. For countably many
names, adequate comparison filters actually exist. Interpreting this result
as ground-model preservation still requires the manuscript's internal atomic
name model and internal size bounds; those are not asserted here.
-/

namespace Boffa.UniformTruth

open MembershipLanguage ForcingSemantics GenericQuotient ForcingTruth

universe u v
variable {Coord Index : Type u} {Name : Type v} {κ : Cardinal.{u}}

/-- One condition forces every specified Boolean value of the family. -/
def Profile (F : AtomicForcing (SmallBits κ Coord) Name)
    (n : Index → ℕ) (φ : ∀ i, Formula (n i)) (env : ∀ i, Fin (n i) → Name)
    (p : SmallBits κ Coord) (values : Index → Bool) : Prop :=
  ∀ i, (values i = true → Forces F p (φ i) (env i)) ∧
    (values i = false → Forces F p (φ i).neg (env i))

/-- The simultaneous decision predicate is concrete, with an actual value
function as its witness. -/
def CompleteDecision (F : AtomicForcing (SmallBits κ Coord) Name)
    (n : Index → ℕ) (φ : ∀ i, Formula (n i)) (env : ∀ i, Fin (n i) → Name)
    (p : SmallBits κ Coord) : Prop := ∃ values, Profile F n φ env p values

/-- The actual closure/fusion theorem decides the full small family. -/
theorem exists_profile_below (hκ : κ.IsRegular) (hIndex : Cardinal.mk Index < κ)
    (F : AtomicForcing (SmallBits κ Coord) Name)
    (n : Index → ℕ) (φ : ∀ i, Formula (n i)) (env : ∀ i, Fin (n i) → Name)
    (p : SmallBits κ Coord) :
    ∃ (q : SmallBits κ Coord) (values : Index → Bool),
      q ≤ p ∧ Profile F n φ env q values := by
  classical
  let D : Index → SmallBits κ Coord → Prop := fun i q => Decision F (φ i) (env i) q
  have hdense : ∀ i, SmallBits.Dense (D i) := fun i => decision_dense F (φ i) (env i)
  have hopen : ∀ i, SmallBits.Open (D i) := by
    intro i q r hq hrq
    exact decision_mono F (φ i) (env i) hrq hq
  obtain ⟨q, hqp, hq⟩ := SmallBits.meets_dense_family hκ hIndex p D hdense hopen
  let values : Index → Bool := fun i => if Forces F q (φ i) (env i) then true else false
  refine ⟨q, values, hqp, ?_⟩
  intro i
  by_cases hi : Forces F q (φ i) (env i)
  · refine ⟨fun _ => hi, ?_⟩
    intro hf
    simp [values, hi] at hf
  · refine ⟨?_, fun _ => (hq i).resolve_left hi⟩
    intro ht
    simp [values, hi] at ht

theorem completeDecision_dense (hκ : κ.IsRegular) (hIndex : Cardinal.mk Index < κ)
    (F : AtomicForcing (SmallBits κ Coord) Name)
    (n : Index → ℕ) (φ : ∀ i, Formula (n i)) (env : ∀ i, Fin (n i) → Name) :
    ForcingSemantics.Dense (CompleteDecision F n φ env) := by
  intro p
  obtain ⟨q, values, hqp, hvalues⟩ := exists_profile_below hκ hIndex F n φ env p
  exact ⟨q, hqp, values, hvalues⟩

/-- The same fixed profile is true in every adequate quotient through the
deciding condition. This implication uses the proved forcing truth theorem. -/
theorem truth_iff_profile (F : AtomicForcing (SmallBits κ Coord) Name)
    (n : Index → ℕ) (φ : ∀ i, Formula (n i)) (env : ∀ i, Fin (n i) → Name)
    (p : SmallBits κ Coord) (values : Index → Bool) (hp : Profile F n φ env p values)
    (G : Set (SmallBits κ Coord)) (hG : OrderFilter G) (hAdeq : Adequate F G)
    (hpG : p ∈ G) (i : Index) :
    Realize (GenericQuotient.relation F G hG) (φ i)
      (fun j => nameClass F G hG (env i j)) ↔ values i = true := by
  cases hv : values i with
  | false =>
      have hneg := ForcingTruth.sound F G hG hAdeq (φ i).neg (env i) hpG ((hp i).2 hv)
      have hn := (realize_neg (φ i) _).mp hneg
      simp [hv, hn]
  | true =>
      have hpos := ForcingTruth.sound F G hG hAdeq (φ i) (env i) hpG ((hp i).1 hv)
      simp [hv, hpos]

/-- Meeting one proved dense set gives a simultaneous determining condition
inside the specified filter. No truth profile is assumed. -/
theorem local_profile_of_meeting
    (F : AtomicForcing (SmallBits κ Coord) Name)
    (n : Index → ℕ) (φ : ∀ i, Formula (n i)) (env : ∀ i, Fin (n i) → Name)
    (G : Set (SmallBits κ Coord))
    (hmeets : ∃ p ∈ G, CompleteDecision F n φ env p) :
    ∃ p ∈ G, ∃ values : Index → Bool, Profile F n φ env p values ∧
      ∀ (H : Set (SmallBits κ Coord)) (hH : OrderFilter H), Adequate F H → p ∈ H →
        ∀ i, Realize (GenericQuotient.relation F H hH) (φ i)
          (fun j => nameClass F H hH (env i j)) ↔ values i = true := by
  obtain ⟨p, hpG, values, hvalues⟩ := hmeets
  exact ⟨p, hpG, values, hvalues,
    fun H hH hAdeq hpH i => truth_iff_profile F n φ env p values hvalues H hH hAdeq hpH i⟩

/-- For countably many names, the determining condition lies in an actually
constructed adequate filter. Thus the uniform profile is nonvacuously
realized, and persists in every adequate comparison quotient through q. -/
theorem exists_realized_uniform_profile [Countable Name]
    (hκ : κ.IsRegular) (hIndex : Cardinal.mk Index < κ)
    (F : AtomicForcing (SmallBits κ Coord) Name)
    (n : Index → ℕ) (φ : ∀ i, Formula (n i)) (env : ∀ i, Fin (n i) → Name)
    (p : SmallBits κ Coord) :
    ∃ (q : SmallBits κ Coord) (values : Index → Bool)
      (G : Set (SmallBits κ Coord)) (_hG : OrderFilter G),
      q ≤ p ∧ q ∈ G ∧ p ∈ G ∧ Adequate F G ∧ Profile F n φ env q values ∧
      ∀ (H : Set (SmallBits κ Coord)) (hH : OrderFilter H), Adequate F H → q ∈ H →
        ∀ i, Realize (GenericQuotient.relation F H hH) (φ i)
          (fun j => nameClass F H hH (env i j)) ↔ values i = true := by
  obtain ⟨q, values, hqp, hvalues⟩ := exists_profile_below hκ hIndex F n φ env p
  obtain ⟨G, hG, hqG, hAdeq⟩ := TruthGeneric.exists_adequate_filter F q
  refine ⟨q, values, G, hG, hqp, hqG, hG.upward q hqG p hqp, hAdeq, hvalues, ?_⟩
  exact fun H hH hHAdeq hqH i => truth_iff_profile F n φ env q values hvalues H hH hHAdeq hqH i

end Boffa.UniformTruth
