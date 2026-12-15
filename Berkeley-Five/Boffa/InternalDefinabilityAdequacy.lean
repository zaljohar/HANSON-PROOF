import Boffa.InternalFormulaCompilation
import Boffa.InternalSetDefinability

/-!
# Every standard first-order definable subset is in the concrete Def

The compiler produces an actual internal program code independent of A.
Actual parameter graphs and actual prepend then connect its satisfaction
to standard set-structure semantics. This proves the full standard-formula
inclusion into the concrete internal definability operation, with no
semantic callback and no assumption that all internal codes are standard.
-/

namespace Boffa.InternalDefinabilityAdequacy

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalSequenceCons InternalFormulaCodes
  InternalSetSatisfaction InternalValuations InternalFormulaCompilation

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The code and represented parameter sequence define the intended standard
subset, including the exact bound by A. -/
theorem represented_standard_subset (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 1)) {e A s : M} (params : Fin n → M)
    (he : ∀ (A : M) (env : Fin (n + 1) → M) (t : M),
      Represents hZF A env t → (Sat E A e t ↔ RealizeWithin E A φ env))
    (hs : Represents hZF A params s) (x : M) :
    E x (InternalSetDefinability.definedSubset hZF A e s) ↔
      E x A ∧ RealizeWithin E A φ (extend x params) := by
  rw [InternalSetDefinability.mem_definedSubset hZF A e s x]
  constructor
  · rintro ⟨hx, t, ht, hsat⟩
    exact ⟨hx, (he A (extend x params) t (represents_cons hZF hs hx ht)).mp hsat⟩
  · rintro ⟨hx, hφ⟩
    obtain ⟨t, ht, _⟩ := exists_unique_cons hZF (represents_finiteSequence hZF hs) hx
    exact ⟨hx, t, ht, (he A (extend x params) t (represents_cons hZF hs hx ht)).mpr hφ⟩

/-- All standard formulas with all standard finite parameter tuples are
represented by actual members of the concrete Def set. -/
theorem exists_standard_defined_subset (hZF : ZFModel E) (A : M) {n : ℕ}
    (φ : Formula (n + 1)) (params : Fin n → M)
    (hparams : ∀ i : Fin n, E (params i) A) :
    ∃ X : M, E X (InternalSetDefinability.Def hZF A) ∧
      ∀ x : M, E x X ↔ E x A ∧ RealizeWithin E A φ (extend x params) := by
  obtain ⟨e, heCode, he⟩ := exists_code_adequate hZF φ
  obtain ⟨s, hs⟩ := exists_representation hZF A params hparams
  refine ⟨InternalSetDefinability.definedSubset hZF A e s,
    InternalSetDefinability.definedSubset_mem_Def hZF
      ((mem_codes hZF e).mp heCode) (represents_finiteSequence hZF hs), ?_⟩
  exact represented_standard_subset hZF φ params he hs

theorem standard_definable_mem_Def (hZF : ZFModel E) {A X : M} {n : ℕ}
    (φ : Formula (n + 1)) (params : Fin n → M)
    (hparams : ∀ i : Fin n, E (params i) A)
    (hX : ∀ x : M, E x X ↔ E x A ∧ RealizeWithin E A φ (extend x params)) :
    E X (InternalSetDefinability.Def hZF A) := by
  obtain ⟨Y, hY, hmem⟩ := exists_standard_defined_subset hZF A φ params hparams
  have hXY : X = Y := hZF.extensionality X Y (fun x => (hX x).trans (hmem x).symm)
  exact hXY.symm ▸ hY

end Boffa.InternalDefinabilityAdequacy
