import ReferenceNF

open Boffa


theorem frozenForward : BoffaTheory.ConZF → BoffaTheory.ConBoffa :=
  BoffaTheory.conBoffa_of_conZF

theorem frozenConverse : BoffaTheory.ConBoffa → BoffaTheory.ConZF :=
  BoffaTheory.conZF_of_conBoffa

theorem frozenShift : BoffaTheory.CountableZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop)
      (j : MembershipLanguage.MembershipIso E E),
      MembershipLanguage.ZFModel E ∧
        ∃ x c p, ScottCardinals.Scott E x c ∧ MembershipLanguage.IsPowerset E x p ∧
          ScottCardinals.Scott E p (j.toEquiv c) :=
  show BoffaTheory.CountableZF → BoffaTheory.CountableShift from
    BoffaTheory.countableShift_of_countableZF

universe u
/-- The mixed Separation instance forbidden by the manuscript. -/
theorem frozenDiagonal {M : Type u} (D : Bool → M → M → Prop) (c : ℕ → M)
    (h : ∀ p ∈ BoffaTheory.theory, RelationalLogic.Holds D c p) :
    ∃ x f : M, ¬ ∃ d : M, ∀ a,
      D false a d ↔ D false a x ∧ RelationalLogic.Realize D c BoffaTheory.diagonalFormula
        (InternalFunctions.params2 a f) :=
  BoffaTheory.model_diagonal_separation_fails D c h

/-- The original theory proves the negation of the mixed Separation axiom. -/
theorem frozenDiagonalProvable :
    RelationalLogic.Provable BoffaTheory.theory BoffaTheory.diagonalSeparation.neg :=
  BoffaTheory.provable_not_diagonalSeparation

theorem frozenGraphUndefinability {M : Type u} {E : M → M → Prop}
    (hz : MembershipLanguage.ZFModel E) (j : MembershipLanguage.MembershipIso E E)
    (h : ScottCardinals.ShiftModel E j) :
    ∃ x : M, ∀ (n : ℕ) (graph : MembershipLanguage.Formula ((n + 1) + 1)) (env : Fin n → M),
      ¬ (∀ a : M, E a x → ∀ b : M, MembershipLanguage.Realize E graph
        (MembershipLanguage.extend a (MembershipLanguage.extend b env)) ↔ j.toEquiv a = b) := by
  exact BoffaTheory.exists_graph_undefinability_domain hz j h

theorem frozenUnrepresentedRestriction {M : Type u} {E : M → M → Prop}
    (hz : MembershipLanguage.ZFModel E) (j : MembershipLanguage.MembershipIso E E)
    (h : ScottCardinals.ShiftModel E j) :
    ∃ x : M, ¬ ∃ g : M, ∀ a : M, E a x → ∀ b : M,
      InternalFunctionFormulas.Rel E g a b ↔ j.toEquiv a = b := by
  exact BoffaTheory.exists_unrepresented_graph_restriction hz j h

theorem frozenStrictOrbit {M : Type u} {E : M → M → Prop}
    (hz : MembershipLanguage.ZFModel E) (j : MembershipLanguage.MembershipIso E E)
    (h : ScottCardinals.ShiftModel E j) :
    ∃ x c : ℕ → M,
      (∀ n, ScottCardinals.Scott E (x n) (c n) ∧
        ScottCardinals.Scott E (InternalSets.power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n →
        (InternalCardinals.Injects E (x m) (x n) ∧ ¬ InternalCardinals.Injects E (x n) (x m)) ∧
        c m ≠ c n) :=
  ScottCardinals.exists_strict_scott_orbit hz j h

theorem frozenCountableOrbit : BoffaTheory.ConZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop)
      (j : MembershipLanguage.MembershipIso E E) (hz : MembershipLanguage.ZFModel E) (x c : ℕ → M),
      (∀ n, ScottCardinals.Scott E (x n) (c n) ∧
        ScottCardinals.Scott E (InternalSets.power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n →
        (InternalCardinals.Injects E (x m) (x n) ∧ ¬ InternalCardinals.Injects E (x n) (x m)) ∧
        c m ≠ c n) :=
  BoffaTheory.countable_scott_orbit_of_conZF

theorem frozenIntegerOrbit {M : Type u} {E : M → M → Prop}
    (hz : MembershipLanguage.ZFModel E) (j : MembershipLanguage.MembershipIso E E)
    (h : ScottCardinals.ShiftModel E j) :
    ∃ x c : ℤ → M,
      (∀ n, ScottCardinals.Scott E (x n) (c n) ∧
        ScottCardinals.Scott E (InternalSets.power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n →
        (InternalCardinals.Injects E (x m) (x n) ∧ ¬ InternalCardinals.Injects E (x n) (x m)) ∧
        c m ≠ c n) :=
  ScottCardinals.exists_bi_infinite_scott_orbit hz j h

theorem frozenCountableIntegerOrbit : BoffaTheory.ConZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop)
      (j : MembershipLanguage.MembershipIso E E) (hz : MembershipLanguage.ZFModel E) (x c : ℤ → M),
      (∀ n, ScottCardinals.Scott E (x n) (c n) ∧
        ScottCardinals.Scott E (InternalSets.power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n →
        (InternalCardinals.Injects E (x m) (x n) ∧ ¬ InternalCardinals.Injects E (x n) (x m)) ∧
        c m ≠ c n) :=
  BoffaTheory.countable_bi_infinite_scott_orbit_of_conZF


theorem frozenBoffaToNF :
    RelationalLogic.Consistent BoffaTheory.theory → RelationalLogic.Consistent ReferenceNF.theory := by
  rw [ReferenceNF.theory_eq]
  exact NewFoundations.conNF_of_conBoffa

theorem frozenZFToNF :
    RelationalLogic.Consistent (BoffaTheory.zf ()) → RelationalLogic.Consistent ReferenceNF.theory := by
  rw [ReferenceNF.theory_eq]
  exact NewFoundations.conNF_of_conZF

theorem frozenShiftToNFModel : BoffaTheory.CountableShift →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop), ReferenceNF.Models E := by
  intro h
  obtain ⟨M, hM, E, c, hNF⟩ := NewFoundations.countable_model_of_shift h
  exact ⟨M, hM, E, (ReferenceNF.models_iff c).mp (ReferenceNF.theory_eq.symm ▸ hNF)⟩

theorem frozenZFToNFModel : BoffaTheory.ConZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop), ReferenceNF.Models E := by
  intro h
  obtain ⟨M, hM, E, c, hNF⟩ := NewFoundations.countable_model_of_conZF h
  exact ⟨M, hM, E, (ReferenceNF.models_iff c).mp (ReferenceNF.theory_eq.symm ▸ hNF)⟩
