import Boffa.InternalConstructibleClass

/-!
# Fixed-formula induction over the concrete hierarchy

A class specified by one standard formula contains every member of the
concrete hierarchy when it contains the zero stage and is closed under
valid defining operations on actual internally finite parameter graphs.
The induction predicate itself is a fixed standard formula. Induction is
performed inside an actual ordinal bound, so no external well-foundedness
or standardness of the model is assumed.

This is a generic induction principle. Its zero-stage and operation-closure
premises are explicit; concrete term representation must prove them.
-/

namespace Boffa.InternalHierarchyInduction

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalTransitiveClosure InternalFiniteSequences
  InternalFormulaCodes InternalSatisfactionHierarchy InternalConstructibleClass

universe u
variable {M : Type u} {E : M → M → Prop}

/-- In `[x,V,alpha,A,params]`, select `[x,params]`. -/
def levelClassVars {n : ℕ} : Fin (n + 1) → Fin (n + 4) :=
  Fin.cases 0 (fun i => i.succ.succ.succ.succ)

theorem levelClass_valuation {n : ℕ} (x V α A : M) (params : Fin n → M) :
    (fun i => extend x (extend V (extend α (extend A params))) (levelClassVars i)) =
      extend x params := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- Slots `[alpha,A,params]`: every member of every stage at alpha satisfies phi. -/
def levelClassFormula {n : ℕ} (φ : Formula (n + 1)) : Formula (n + 2) :=
  .all ((levelAt 1 0 2).implies
    (.all ((Formula.member 0 1).implies (φ.rename levelClassVars))))

theorem realize_levelClassFormula {n : ℕ} (φ : Formula (n + 1))
    (params : Fin n → M) (α A : M) :
    Realize E (levelClassFormula φ) (extend α (extend A params)) ↔
      ∀ V : M, IsLevel E A α V → ∀ x : M, E x V →
        Realize E φ (extend x params) := by
  simp only [levelClassFormula, Realize, realize_levelAt, realize_rename,
    levelClass_valuation]
  rfl

/-- A definable class closed under the actual defining operation contains
all members of stages below an actual ordinal bound. -/
theorem all_levels_below (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 1)) (params : Fin n → M) (A : M) {I : M}
    (hI : IsOrdinal E I)
    (hzero : ∀ x : M, E x (transitiveClosure hZF (singleton hZF A)) →
      Realize E φ (extend x params))
    (hstep : ∀ α V e s z : M, IsLevel E A α V → IsCode E e →
      IsFiniteSequence E s V →
      (∀ i x : M, Rel E s i x → Realize E φ (extend x params)) →
      InternalDefinableOperation.Value E A α e s z →
        Realize E φ (extend z params)) :
    ∀ α : M, E α I → ∀ V : M, IsLevel E A α V →
      ∀ x : M, E x V → Realize E φ (extend x params) := by
  classical
  have hind := InternalInduction.transitive_bound_induction hZF I
    (fun x y hx hy => hI.1 x hx y hy) (levelClassFormula φ) (extend A params) (by
      intro α _ ih
      apply (realize_levelClassFormula φ params α A).mpr
      intro V hV x hx
      by_cases he : IsEmpty E α
      · have hα := empty_unique hZF he
        subst α
        have hVeq := (isLevel_zero_iff hZF A V).mp hV
        exact hzero x (hVeq ▸ hx)
      · by_cases hs : ∃ β : M, IsSuccessor E α β
        · obtain ⟨β, hβ⟩ := hs
          have hβα := InternalDefinabilityHierarchy.successor_mem hβ
          have hβord := isOrdinal_of_mem (isOrdinal_of_isLevel hV) hβα
          obtain ⟨B, hB, _⟩ := exists_unique_level hZF A hβord
          have hαeq := (isSuccessor_iff hZF α β).mp hβ
          have hV' : IsLevel E A (succ hZF β) V := hαeq ▸ hV
          obtain ⟨e, s, he, hs, hxvalue⟩ :=
            (InternalDefinableOperation.mem_successor_iff_value hZF hB hV').mp hx
          have hparams : ∀ i z : M, Rel E s i z → Realize E φ (extend z params) := by
            intro i z hiz
            obtain ⟨m, _, hsm⟩ := hs
            have hzB := (rel_typed hZF hsm.1.1 hiz).2
            exact (realize_levelClassFormula φ params β A).mp (ih β hβα) B hB z hzB
          exact hstep β B e s x hB he hs hparams hxvalue
        · have hlimit : InternalDefinabilityHierarchy.IsLimit E α :=
            ⟨isOrdinal_of_isLevel hV, he, hs⟩
          obtain ⟨β, hβα, B, hB, hxB⟩ :=
            (isLevel_limit_mem_iff hZF hlimit hV x).mp hx
          exact (realize_levelClassFormula φ params β A).mp (ih β hβα) B hB x hxB)
  intro α hα V hV x hx
  exact (realize_levelClassFormula φ params α A).mp (hind α hα) V hV x hx

/-- The internal ordinal bound can be chosen as the successor of the
specified stage index; no external transfinite induction is performed. -/
theorem of_isLevel (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 1)) (params : Fin n → M) (A : M)
    (hzero : ∀ x : M, E x (transitiveClosure hZF (singleton hZF A)) →
      Realize E φ (extend x params))
    (hstep : ∀ α V e s z : M, IsLevel E A α V → IsCode E e →
      IsFiniteSequence E s V →
      (∀ i x : M, Rel E s i x → Realize E φ (extend x params)) →
      InternalDefinableOperation.Value E A α e s z →
        Realize E φ (extend z params))
    {α V x : M} (hV : IsLevel E A α V) (hx : E x V) :
    Realize E φ (extend x params) :=
  all_levels_below hZF φ params A
    (isOrdinal_succ hZF (isOrdinal_of_isLevel hV)) hzero hstep α
    ((mem_succ hZF α α).mpr (Or.inr rfl)) V hV x hx

/-- Every hierarchy member satisfies the given fixed formula once the
two explicit closure obligations have been proved. -/
theorem of_inHierarchy (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 1)) (params : Fin n → M) (A : M)
    (hzero : ∀ x : M, E x (transitiveClosure hZF (singleton hZF A)) →
      Realize E φ (extend x params))
    (hstep : ∀ α V e s z : M, IsLevel E A α V → IsCode E e →
      IsFiniteSequence E s V →
      (∀ i x : M, Rel E s i x → Realize E φ (extend x params)) →
      InternalDefinableOperation.Value E A α e s z →
        Realize E φ (extend z params))
    {x : M} (hx : InHierarchy E A x) : Realize E φ (extend x params) := by
  obtain ⟨α, V, hV, hxV⟩ := hx
  exact of_isLevel hZF φ params A hzero hstep hV hxV

end Boffa.InternalHierarchyInduction
