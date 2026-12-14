import Boffa.InternalPairHull

/-!
# Monotonicity of actual finite inflation histories

The invariant is one explicit standard first-order formula, proved by
induction on the actual internal omega. No external finite enumeration or
induction on arbitrary external predicates is used.
-/

namespace Boffa.InternalPairRunOrder

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalUnboundedFunctions InternalPairHull

universe u
variable {M : Type u} {E : M → M → Prop}

def subsetAt {n : ℕ} (a b : Fin n) : Formula n :=
  subsetFormula.rename (binaryVars a b)

@[simp]
theorem realize_subsetAt (E : M → M → Prop) {n : ℕ}
    (a b : Fin n) (env : Fin n → M) :
    Realize E (subsetAt a b) env ↔ Subset E (env a) (env b) := by
  simp only [subsetAt, realize_rename, realize_subsetFormula]
  rfl

/-- Slots `[j,f,A]`: every represented stage-j value contains the seed
and every represented value at an earlier index. -/
def stageFormula : Formula 3 :=
  .all ((relAt 2 1 0).implies
    ((subsetAt 3 0).and
      (.all (.all ((Formula.member 1 3).implies
        ((relAt 4 1 0).implies (subsetAt 0 2)))))))

@[simp]
theorem realize_stageFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E stageFormula env ↔
      ∀ y : M, Rel E (env 1) (env 0) y →
        Subset E (env 2) y ∧ ∀ i x : M, E i (env 0) → Rel E (env 1) i x → Subset E x y := by
  simp only [stageFormula, Realize, realize_relAt, realize_and, realize_subsetAt]
  rfl

/-- The internal induction proves the inclusion invariant even when a
finite ground history has externally nonstandard length. -/
theorem run_state_properties (hZF : ZFModel E) {f n A : M}
    (hn : E n (omega hZF)) (hf : Run E f n A (empty hZF)) :
    ∀ j y : M, E j (omega hZF) → Rel E f j y →
      Subset E A y ∧ ∀ i x : M, E i j → Rel E f i x → Subset E x y := by
  have hf' := (run_iff hZF f n A).mp hf
  let params := params2 f A
  have hstage : ∀ j : M, E j (omega hZF) →
      Realize E stageFormula (extend j params) := by
    apply omega_induction hZF stageFormula params
    · apply (realize_stageFormula E _).mpr
      intro y hzy
      have hy : y = A := hf'.1.2.1 _ y A hzy hf'.2.1
      subst y
      refine ⟨fun _ hz => hz, ?_⟩
      intro i x hi _
      exact False.elim (mem_empty hZF i hi)
    · intro j _ ih
      apply (realize_stageFormula E _).mpr
      intro y hjy
      have hjdom : E j (succ hZF n) :=
        (isOrdinal_succ hZF (natural_isOrdinal hZF hn)).1 _
          (functionOn_typed hZF hf'.1 hjy) j ((mem_succ hZF j j).mpr (Or.inr rfl))
      obtain ⟨z, hjz⟩ := hf'.1.2.2 j hjdom
      have hzy : Subset E z y := inflation_extends
        (hf'.2.2 j (succ hZF j) z y (fun x => mem_succ hZF x j) hjz hjy)
      have hprev := (realize_stageFormula E _).mp ih z hjz
      refine ⟨fun x hx => hzy x (hprev.1 x hx), ?_⟩
      intro i x hij hix
      rcases (mem_succ hZF i j).mp hij with hij | hij
      · exact fun t ht => hzy t (hprev.2 i x hij hix t ht)
      · subst i
        have hxz := hf'.1.2.1 j x z hix hjz
        exact hxz.symm ▸ hzy
  intro j y hj hjy
  exact (realize_stageFormula E _).mp (hstage j hj) y hjy

theorem run_index_natural (hZF : ZFModel E) {f n A i x : M}
    (hn : E n (omega hZF)) (hf : Run E f n A (empty hZF))
    (hix : Rel E f i x) : E i (omega hZF) :=
  omega_transitive hZF (succ hZF n) (succ_mem_omega hZF hn) i
    (functionOn_typed hZF ((run_iff hZF f n A).mp hf).1 hix)

theorem run_contains_initial (hZF : ZFModel E) {f n A i x : M}
    (hn : E n (omega hZF)) (hf : Run E f n A (empty hZF))
    (hix : Rel E f i x) : Subset E A x :=
  (run_state_properties hZF hn hf i x (run_index_natural hZF hn hf hix) hix).1

theorem run_monotone (hZF : ZFModel E) {f n A i j x y : M}
    (hn : E n (omega hZF)) (hf : Run E f n A (empty hZF))
    (hij : E i j) (hix : Rel E f i x) (hjy : Rel E f j y) : Subset E x y :=
  (run_state_properties hZF hn hf j y (run_index_natural hZF hn hf hjy) hjy).2 i x hij hix

theorem run_monotone_le (hZF : ZFModel E) {f n A i j x y : M}
    (hn : E n (omega hZF)) (hf : Run E f n A (empty hZF))
    (hij : E i j ∨ i = j) (hix : Rel E f i x) (hjy : Rel E f j y) : Subset E x y := by
  rcases hij with hij | hij
  · exact run_monotone hZF hn hf hij hix hjy
  · subst j
    have hxy := ((run_iff hZF f n A).mp hf).1.2.1 i x y hix hjy
    subst y
    exact fun _ hz => hz

/-- Monotonicity also compares states coming from different actual finite
histories. Agreement identifies the earlier state with the later history's
value at the same represented index. -/
theorem runs_monotone (hZF : ZFModel E) {f g n m A i j x y : M}
    (hn : E n (omega hZF)) (hm : E m (omega hZF))
    (hf : Run E f n A (empty hZF)) (hg : Run E g m A (empty hZF))
    (hij : E i j ∨ i = j) (hix : Rel E f i x) (hjy : Rel E g j y) :
    Subset E x y := by
  have hg' := (run_iff hZF g m A).mp hg
  have hiG : E i (succ hZF m) := by
    rcases hij with hij | hij
    · exact (isOrdinal_succ hZF (natural_isOrdinal hZF hm)).1 j
        (functionOn_typed hZF hg'.1 hjy) i hij
    · exact hij.symm ▸ functionOn_typed hZF hg'.1 hjy
  obtain ⟨z, hiz⟩ := hg'.1.2.2 i hiG
  have hxz := runs_agree hZF hn hm hf hg i (run_index_natural hZF hn hf hix) x z hix hiz
  subst z
  exact run_monotone_le hZF hm hg hij hiz hjy

end Boffa.InternalPairRunOrder
