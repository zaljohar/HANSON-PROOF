import Boffa.InternalGenericFunction
import Boffa.InternalBitNames

/-!
# The internal triple-coordinate specialization

The manuscript uses coordinates I × κ × κ. Here that carrier is an actual
ground set, constructed from internal Cartesian products. Its members are
exactly the right-nested Kuratowski triples ⟨i,⟨α,β⟩⟩ with the indicated
internal membership bounds. Thus the internally small partial-function
construction specializes to exactly these coordinates and the actual two
Boolean values.

I and κ remain supplied ground sets. This module does not construct the
manuscript's I or prove that κ is the successor cardinal of |V_{ω²}|.
No ambient regularity or ambient partial-function carrier is substituted.
-/

namespace Boffa.InternalTripleForcing

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalForcing InternalFreshConditions InternalBitNames

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def triple (hZF : ZFModel E) (i α β : M) : M :=
  orderedPair hZF i (orderedPair hZF α β)

theorem triple_eq_iff (hZF : ZFModel E) (i α β j γ δ : M) :
    triple hZF i α β = triple hZF j γ δ ↔ i = j ∧ α = γ ∧ β = δ := by
  simp only [triple, orderedPair_eq_iff]

/-- The represented coordinate set, with right-nested pair convention. -/
noncomputable def coordinates (hZF : ZFModel E) (I κ : M) : M :=
  product hZF I (product hZF κ κ)

theorem mem_coordinates (hZF : ZFModel E) (x I κ : M) :
    E x (coordinates hZF I κ) ↔
      ∃ i : M, E i I ∧ ∃ α : M, E α κ ∧ ∃ β : M, E β κ ∧ x = triple hZF i α β := by
  change E x (product hZF I (product hZF κ κ)) ↔ _
  rw [mem_product hZF x I (product hZF κ κ)]
  constructor
  · rintro ⟨i, hi, y, hy, hxy⟩
    obtain ⟨α, hα, β, hβ, hy⟩ := (mem_product hZF y κ κ).mp hy
    exact ⟨i, hi, α, hα, β, hβ, by simpa only [hy, triple] using hxy⟩
  · rintro ⟨i, hi, α, hα, β, hβ, h⟩
    exact ⟨i, hi, orderedPair hZF α β,
      (mem_product hZF _ κ κ).mpr ⟨α, hα, β, hβ, rfl⟩, h⟩

theorem triple_mem_coordinates (hZF : ZFModel E) {I κ i α β : M}
    (hi : E i I) (hα : E α κ) (hβ : E β κ) :
    E (triple hZF i α β) (coordinates hZF I κ) :=
  (mem_coordinates hZF _ I κ).mpr ⟨i, hi, α, hα, β, hβ, rfl⟩

abbrev TripleInput (E : M → M → Prop) (I κ : M) :=
  Coordinate E I × (Coordinate E κ × Coordinate E κ)

/-- Coding all and only the actual ground coordinate triples. -/
noncomputable def encode (hZF : ZFModel E) (I κ : M)
    (t : TripleInput E I κ) : Coordinate E (coordinates hZF I κ) :=
  ⟨triple hZF t.1.val t.2.1.val t.2.2.val,
    triple_mem_coordinates hZF t.1.property t.2.1.property t.2.2.property⟩

theorem encode_injective (hZF : ZFModel E) (I κ : M) :
    Function.Injective (encode hZF I κ) := by
  intro s t h
  have hval : triple hZF s.1.val s.2.1.val s.2.2.val =
      triple hZF t.1.val t.2.1.val t.2.2.val :=
    congrArg (fun x : Coordinate E (coordinates hZF I κ) => x.val) h
  have heq := (triple_eq_iff hZF s.1.val s.2.1.val s.2.2.val
    t.1.val t.2.1.val t.2.2.val).mp hval
  exact Prod.ext (Subtype.ext heq.1)
    (Prod.ext (Subtype.ext heq.2.1) (Subtype.ext heq.2.2))

theorem encode_surjective (hZF : ZFModel E) (I κ : M) :
    Function.Surjective (encode hZF I κ) := by
  intro x
  obtain ⟨i, hi, α, hα, β, hβ, h⟩ := (mem_coordinates hZF x.val I κ).mp x.property
  exact ⟨(⟨i, hi⟩, (⟨α, hα⟩, ⟨β, hβ⟩)), Subtype.ext h.symm⟩

noncomputable def coordinateEquiv (hZF : ZFModel E) (I κ : M) :
    TripleInput E I κ ≃ Coordinate E (coordinates hZF I κ) :=
  Equiv.ofBijective (encode hZF I κ) ⟨encode_injective hZF I κ, encode_surjective hZF I κ⟩

/-- Actual small partial Boolean graphs on I × κ × κ. -/
noncomputable def forcing (hZF : ZFModel E) (I κ : M) : GroundPoset.Poset E :=
  poset hZF (coordinates hZF I κ) (booleans hZF) κ

theorem condition_iff (hZF : ZFModel E) (I κ p : M) :
    E p (forcing hZF I κ).carrier ↔
      IsSmallPartialFunction E p (coordinates hZF I κ) (booleans hZF) κ :=
  mem_conditions hZF p (coordinates hZF I κ) (booleans hZF) κ

/-- The poset is obtained inside the arbitrary model, and external
countability then yields a generic filter through its empty condition. -/
theorem exists_generic [Countable M] (hZF : ZFModel E) (I κ : M)
    (hκ : ∃ β : M, E β κ) :
    ∃ G : Set (GroundPoset.Condition (forcing hZF I κ)),
      GroundPoset.Generic (forcing hZF I κ) G ∧
        emptyCondition hZF (coordinates hZF I κ) (booleans hZF) κ hκ ∈ G :=
  exists_ground_generic hZF (coordinates hZF I κ) (booleans hZF) κ hκ

/-- The actual generic graph on the manuscript's triple-coordinate carrier
is a total Boolean function. The equality characterizes every coordinate
and both bits by an actual graph witness from the generic filter. -/
theorem exists_generic_bit_function [Countable M] (hZF : ZFModel E) (I κ : M)
    (hκ : SuccessorClosed hZF κ) (hκmem : ∃ β : M, E β κ) :
    ∃ G : Set (GroundPoset.Condition (forcing hZF I κ)),
      GroundPoset.Generic (forcing hZF I κ) G ∧
        ∃ f : TripleInput E I κ → Bool, ∀ t b,
          (∃ p ∈ G, Rel E p.val (triple hZF t.1.val t.2.1.val t.2.2.val)
            (codeBool hZF b)) ↔ f t = b := by
  classical
  obtain ⟨G, hG, _⟩ := exists_generic hZF I κ hκmem
  let g := InternalGenericFunction.value hZF hκ
    (show ∃ b : M, E b (booleans hZF) from ⟨zero hZF, codeBool_mem hZF false⟩) hG
  have hcode : ∀ t : TripleInput E I κ,
      ∃ b : Bool, codeBool hZF b = (g (encode hZF I κ t)).val := by
    intro t
    exact (mem_booleans_iff_codeBool hZF _).mp (g (encode hZF I κ t)).property
  let f : TripleInput E I κ → Bool := fun t => Classical.choose (hcode t)
  have hf : ∀ t : TripleInput E I κ,
      codeBool hZF (f t) = (g (encode hZF I κ t)).val :=
    fun t => Classical.choose_spec (hcode t)
  refine ⟨G, hG, f, ?_⟩
  intro t b
  have hrel := InternalGenericFunction.unionRel_iff_value hZF hκ
    (show ∃ b : M, E b (booleans hZF) from ⟨zero hZF, codeBool_mem hZF false⟩)
    hG (encode hZF I κ t) (codeBool hZF b)
  change (∃ p ∈ G, Rel E p.val (triple hZF t.1.val t.2.1.val t.2.2.val)
    (codeBool hZF b)) ↔ (g (encode hZF I κ t)).val = codeBool hZF b at hrel
  rw [hrel, ← hf t]
  exact ⟨fun h => codeBool_injective hZF h, fun h => congrArg (codeBool hZF) h⟩

end Boffa.InternalTripleForcing
