import Boffa.InternalBitForcing
import Boffa.GroundForcing

/-!
# A concrete first-order presentation of the internal coordinate forcing

The actual internal condition set, order, tagged coordinate names, equality,
and membership all receive explicit pure-membership formulas with five fixed
ground parameters. Their representation laws are proved from the constructed
sets, codes, and atomic structure, without definability callbacks.

The resulting ground-generic truth theorem is therefore instantiated on the
actual internal poset. The quotient has coordinate points and one distinguished
set name; it is not asserted to be a full set-name extension or a model of ZF.
No ambient regularity, ambient partial-function carrier, or transitive-model
assumption is substituted for the arbitrary ground structure.
-/

namespace Boffa.InternalBitRepresentation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFreshConditions ForcingSemantics ForcingTranslation GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Five fixed parameters: input bound, Boolean target, size bound, zero,
and one. They are all actual objects of the supplied ground structure. -/
noncomputable def parameters (hZF : ZFModel E) (A κ : M) : Fin 5 → M :=
  extend A (extend (InternalBitNames.booleans hZF) (extend κ
    (extend (InternalBitNames.zero hZF) (extend (InternalBitNames.one hZF) Fin.elim0))))

/-- Pick `[name,A,zero,one]` from `[name,A,B,κ,zero,one]`. -/
def nameVariables : Fin 4 → Fin 6 :=
  Fin.cases 0 (Fin.cases 1 (binaryVars 4 5))

/-- Pick `[p,a,b,A,zero,one]` from `[p,a,b,A,B,κ,zero,one]`. -/
def memberVariables : Fin 6 → Fin 8 :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (binaryVars 6 7))))

/-- Every field is an actual formula. The condition formula is the actual
internal small-graph predicate and order is reverse graph inclusion. -/
def language : ForcingTranslation.Language 5 where
  isCondition := smallPartialFunctionFormula.rename (Fin.castAdd 2)
  isName := InternalBitNames.nameFormula.rename nameVariables
  below := subsetFormula.rename (binaryVars 1 0)
  eqv := .equal 1 2
  member := InternalBitNames.memberFormula.rename memberVariables

/-- The concrete condition/name/atomic interpretation supplies every field
of the forcing compiler's representation interface by proof. -/
theorem representation (hZF : ZFModel E) (A κ : M)
    (hκ : SuccessorClosed hZF κ) :
    Representation language E (parameters hZF A κ)
      (InternalBitForcing.atomic hZF A κ hκ)
      Subtype.val (InternalBitNames.code hZF A) where
  condition_iff := by
    intro x
    change Realize E (smallPartialFunctionFormula.rename (Fin.castAdd 2))
      (extend x (parameters hZF A κ)) ↔ _
    rw [realize_rename, realize_smallPartialFunctionFormula]
    change IsSmallPartialFunction E x A (InternalBitNames.booleans hZF) κ ↔ _
    constructor
    · intro hx
      exact ⟨⟨x, (InternalForcing.mem_conditions hZF x A _ κ).mpr hx⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact InternalForcing.condition_small hZF p
  name_iff := by
    intro x
    change Realize E (InternalBitNames.nameFormula.rename nameVariables)
      (extend x (parameters hZF A κ)) ↔ _
    rw [realize_rename, InternalBitNames.realize_nameFormula_raw]
    simpa only [InternalBitNames.realize_nameFormula_raw] using!
      InternalBitNames.realize_nameFormula hZF A x
  below_iff := by
    intro q p
    change Realize E (subsetFormula.rename (binaryVars 1 0))
      (extend q.val (extend p.val (parameters hZF A κ))) ↔ _
    rw [realize_rename, realize_subsetFormula]
    rfl
  eqv_iff := by
    intro p a b
    change InternalBitNames.code hZF A a = InternalBitNames.code hZF A b ↔ a = b
    exact ⟨fun h => InternalBitNames.code_injective hZF A h,
      congrArg (InternalBitNames.code hZF A)⟩
  member_iff := by
    intro p a b
    change Realize E (InternalBitNames.memberFormula.rename memberVariables)
      (extend p.val (extend (InternalBitNames.code hZF A a)
        (extend (InternalBitNames.code hZF A b) (parameters hZF A κ)))) ↔
      InternalBitNames.Member hZF p.val a b
    rw [realize_rename, InternalBitNames.realize_memberFormula_raw]
    simpa only [InternalBitNames.realize_memberFormula_raw] using!
      InternalBitNames.realize_memberFormula hZF A p.val a b

/-- Every standard formula has its concrete pure-membership forcing
translation for this actual internal coordinate-name structure. -/
theorem realize_forcing (hZF : ZFModel E) (A κ : M)
    (hκ : SuccessorClosed hZF κ) (p : InternalBitForcing.BitCondition hZF A κ)
    {n : ℕ} (a : Formula n) (env : Fin n → InternalBitNames.Name E A) :
    Realize E (language.translate a)
      (valuation (parameters hZF A κ) p.val
        (fun i => InternalBitNames.code hZF A (env i))) ↔
      Forces (InternalBitForcing.atomic hZF A κ hκ) p a env :=
  realize_translate (representation hZF A κ hκ) p a env

/-- Actual ground-generic truth, now with the atomic and definability
interfaces instantiated rather than supplied by the caller. -/
theorem truth (hZF : ZFModel E) (A κ : M) (hκ : SuccessorClosed hZF κ)
    (G : Set (InternalBitForcing.BitCondition hZF A κ))
    (hG : GroundPoset.Generic
      (InternalForcing.poset hZF A (InternalBitNames.booleans hZF) κ) G)
    {n : ℕ} (a : Formula n) (env : Fin n → InternalBitNames.Name E A) :
    Realize (relation (InternalBitForcing.atomic hZF A κ hκ) G hG.filter) a
      (fun i => nameClass (InternalBitForcing.atomic hZF A κ hκ) G hG.filter (env i)) ↔
      ∃ p ∈ G, Forces (InternalBitForcing.atomic hZF A κ hκ) p a env :=
  GroundForcing.truth hZF (representation hZF A κ hκ) G hG a env

/-- For an externally countable ground carrier, every actual internal
condition belongs to a ground-generic quotient with the full standard-formula
truth equivalence. The name carrier is the constructed coordinate structure. -/
theorem exists_generic_with_truth [Countable M] (hZF : ZFModel E) (A κ : M)
    (hκ : SuccessorClosed hZF κ) (p : InternalBitForcing.BitCondition hZF A κ) :
    ∃ (G : Set (InternalBitForcing.BitCondition hZF A κ))
      (hG : GroundPoset.Generic
        (InternalForcing.poset hZF A (InternalBitNames.booleans hZF) κ) G),
      p ∈ G ∧ ∀ (n : ℕ) (a : Formula n) (env : Fin n → InternalBitNames.Name E A),
        Realize (relation (InternalBitForcing.atomic hZF A κ hκ) G hG.filter) a
          (fun i => nameClass (InternalBitForcing.atomic hZF A κ hκ) G hG.filter (env i)) ↔
          ∃ q ∈ G, Forces (InternalBitForcing.atomic hZF A κ hκ) q a env :=
  GroundForcing.exists_generic_with_truth hZF (representation hZF A κ hκ) p

/-- Infinity provides a nonempty successor-closed bound, so the concrete
truth instance has an actual generic realization from the ZF model alone.
The chosen bound is not claimed to be the manuscript's cardinal. -/
theorem exists_bound_generic_with_truth [Countable M] (hZF : ZFModel E) (A : M) :
    ∃ (κ : M) (hκ : SuccessorClosed hZF κ)
      (p : InternalBitForcing.BitCondition hZF A κ)
      (G : Set (InternalBitForcing.BitCondition hZF A κ))
      (hG : GroundPoset.Generic
        (InternalForcing.poset hZF A (InternalBitNames.booleans hZF) κ) G),
      p ∈ G ∧ ∀ (n : ℕ) (a : Formula n) (env : Fin n → InternalBitNames.Name E A),
        Realize (relation (InternalBitForcing.atomic hZF A κ hκ) G hG.filter) a
          (fun i => nameClass (InternalBitForcing.atomic hZF A κ hκ) G hG.filter (env i)) ↔
          ∃ q ∈ G, Forces (InternalBitForcing.atomic hZF A κ hκ) q a env := by
  obtain ⟨κ, hzero, hκ⟩ := exists_successorClosed_bound hZF
  let p := InternalForcing.emptyCondition hZF A (InternalBitNames.booleans hZF) κ
    ⟨empty hZF, hzero⟩
  obtain ⟨G, hG, hpG, hTruth⟩ := exists_generic_with_truth hZF A κ hκ p
  exact ⟨κ, hκ, p, G, hG, hpG, hTruth⟩

end Boffa.InternalBitRepresentation
