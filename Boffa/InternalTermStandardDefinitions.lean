import Boffa.InternalTermClosure
import Boffa.InternalDefinabilityAdequacy

/-!
# Representing standard definable operations by the existing F instructions

A standard finite tuple has an actual valuation graph whose entire range
consists of the displayed parameters. Compiler adequacy then turns a
stage-relative standard definition into an actual F application, with
representation inherited from its parameters. This bridge does not
replace stage-relative semantics by ambient semantics without proof.

Unordered pairing is an instance when both represented inputs belong to
the hierarchy. That membership requirement is essential for arbitrary
seed bounds; no unrestricted closure for arbitrary outside leaves is
asserted.
-/

namespace Boffa.InternalTermStandardDefinitions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalFiniteSequences InternalFormulaCodes
  InternalValuations InternalFormulaCompilation InternalSatisfactionHierarchy
  InternalConstructibleClass InternalTermRepresentability

universe u
variable {M : Type u} {E : M → M → Prop}

/-- This finite enumeration is only for a fixed standard formula arity,
not for an arbitrary internal natural or term-program length. -/
theorem mem_numeral_exists (hZF : ZFModel E) (n : ℕ) {a : M}
    (ha : E a (numeral hZF n)) : ∃ i : Fin n, a = numeral hZF i.val := by
  induction n with
  | zero => exact False.elim (mem_empty hZF a ha)
  | succ n ih =>
    rcases (mem_succ hZF a (numeral hZF n)).mp ha with ha | ha
    · obtain ⟨i, hi⟩ := ih ha
      exact ⟨i.castSucc, hi⟩
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, ha⟩

/-- Every value of the whole actual valuation graph is one displayed
parameter; it is not enough to check only a selected set of edges. -/
theorem represents_rel_values (hZF : ZFModel E) {V s a x : M} {n : ℕ}
    {params : Fin n → M} (hs : Represents hZF V params s) (hax : Rel E s a x) :
    ∃ i : Fin n, a = numeral hZF i.val ∧ x = params i := by
  obtain ⟨i, hai⟩ := mem_numeral_exists hZF n (rel_typed hZF hs.1.1.1 hax).1
  refine ⟨i, hai, ?_⟩
  rw [hai] at hax
  exact hs.1.1.2 _ _ _ hax (hs.2 i)

/-- The standard-definition bridge retains the actual parameter graph
and proves all of its values represented before applying finite assembly. -/
theorem represented_standard_subset (hZF : ZFModel E) {A B α V X : M}
    (hV : IsLevel E A α V) {n : ℕ} (φ : Formula (n + 1)) (params : Fin n → M)
    (hparams : ∀ i : Fin n, E (params i) V)
    (hrep : ∀ i : Fin n, Represented E A B (params i))
    (hX : ∀ x : M, E x X ↔ E x V ∧ RealizeWithin E V φ (extend x params)) :
    Represented E A B X := by
  obtain ⟨e, heCode, he⟩ := exists_code_adequate hZF φ
  obtain ⟨s, hs⟩ := exists_representation hZF V params hparams
  have hdef : X = InternalSetDefinability.definedSubset hZF V e s := by
    apply hZF.extensionality
    intro x
    exact (hX x).trans
      (InternalDefinabilityAdequacy.represented_standard_subset hZF φ params he hs x).symm
  have he' : IsCode E e := (mem_codes hZF e).mp heCode
  have hs' := represents_finiteSequence hZF hs
  have hsr : ∀ i x : M, Rel E s i x → Represented E A B x := by
    intro i x hix
    obtain ⟨j, _, rfl⟩ := represents_rel_values hZF hs hix
    exact hrep j
  apply InternalTermClosure.represented_value hZF (isOrdinal_of_isLevel hV) he' hs' hsr
  apply (InternalDefinableOperation.value_valid_iff hZF hV he' hs').mpr
  rw [hdef]
  exact InternalSetDefinability.definedSubset_defines hZF V e s

/-- A quantifier-free membership definition of an unordered pair.
Slots are `[z,x,y]`. -/
def pairMembersFormula : Formula 3 :=
  (Formula.equal 0 1).neg.implies (Formula.equal 0 2)

theorem realizeWithin_pairMembers (V z x y : M) :
    RealizeWithin E V pairMembersFormula
      (extend z (extend x (extend y Fin.elim0))) ↔ z = x ∨ z = y := by
  classical
  change (¬ z = x → z = y) ↔ z = x ∨ z = y
  simpa only [not_not] using
    (imp_iff_not_or : (¬ z = x → z = y) ↔ ¬¬ z = x ∨ z = y)

/-- Pairing uses a common actual stage containing its two inputs.
The input hierarchy hypotheses cannot be dropped for arbitrary seed B. -/
theorem represented_pair (hZF : ZFModel E) {A B x y : M}
    (hx : InHierarchy E A x) (hy : InHierarchy E A y)
    (hrx : Represented E A B x) (hry : Represented E A B y) :
    Represented E A B (pair hZF x y) := by
  obtain ⟨α, V, _, hV, hsub⟩ := exists_stage_bound hZF A (pair hZF x y) (by
    intro z hz
    rcases (mem_pair hZF z x y).mp hz with rfl | rfl
    · exact hx
    · exact hy)
  let params : Fin 2 → M := extend x (extend y Fin.elim0)
  have hparams : ∀ i : Fin 2, E (params i) V := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · exact hsub x ((mem_pair hZF x x y).mpr (Or.inl rfl))
    · exact hsub y ((mem_pair hZF y x y).mpr (Or.inr rfl))
  apply represented_standard_subset hZF hV pairMembersFormula params hparams (by
    intro i
    exact Fin.cases hrx (fun j => Fin.cases hry (fun k => Fin.elim0 k) j) i)
  intro z
  rw [realizeWithin_pairMembers]
  exact ⟨fun hz => ⟨hsub z hz, (mem_pair hZF z x y).mp hz⟩,
    fun hz => (mem_pair hZF z x y).mpr hz.2⟩

end Boffa.InternalTermStandardDefinitions
