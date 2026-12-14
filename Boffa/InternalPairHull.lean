import Boffa.InternalInfiniteCardinals
import Boffa.InternalUnboundedFunctions
import Boffa.InternalCardinalProducts

/-!
# An actual pair-closed ground hull

Finite iteration of S ↦ S ∪ P(P(S)), followed by Replacement over the
actual internal omega, constructs a ground pair-closed hull of any set.
Finite histories have unbounded output values but are actual ground graphs;
their existence and uniqueness are proved by standard-formula internal
induction. No class recursion or externally chosen family is presumed.
-/

namespace Boffa.InternalPairHull

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOrdinals InternalOmega InternalInfiniteCardinals
  InternalUnboundedFunctions InternalFunctionUpdates InternalCardinals
  InternalCardinalProducts

universe u
variable {M : Type u} {E : M → M → Prop}

def IsInflation (E : M → M → Prop) (b a : M) : Prop :=
  ∀ x : M, E x b ↔ E x a ∨ ∀ u : M, E u x → Subset E u a

def inflationFormula : Formula 2 :=
  .all ((Formula.member 0 1).iff ((Formula.member 0 2).or
    (.all ((Formula.member 0 1).implies
      (.all ((Formula.member 0 1).implies (Formula.member 0 4)))))))

@[simp] theorem realize_inflationFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E inflationFormula env ↔ IsInflation E (env 0) (env 1) := by
  simp only [inflationFormula, Realize, realize_iff, realize_or, IsInflation, MembershipLanguage.Subset]
  rfl

def inflationAt {n : ℕ} (b a : Fin n) : Formula n :=
  inflationFormula.rename (binaryVars b a)

@[simp] theorem realize_inflationAt (E : M → M → Prop) {n : ℕ}
    (b a : Fin n) (env : Fin n → M) :
    Realize E (inflationAt b a) env ↔ IsInflation E (env b) (env a) := by
  simp only [inflationAt, realize_rename, realize_inflationFormula]
  rfl

noncomputable def inflate (hZF : ZFModel E) (A : M) : M :=
  binaryUnion hZF A (power hZF (power hZF A))

theorem isInflation_inflate (hZF : ZFModel E) (A : M) :
    IsInflation E (inflate hZF A) A := by
  intro x
  simp only [inflate, mem_binaryUnion, mem_power, MembershipLanguage.Subset]

theorem inflation_unique (hZF : ZFModel E) {b c a : M}
    (hb : IsInflation E b a) (hc : IsInflation E c a) : b = c :=
  hZF.extensionality b c (fun x => (hb x).trans (hc x).symm)

theorem inflation_extends {b a : M} (hb : IsInflation E b a) : Subset E a b :=
  fun x hx => (hb x).mpr (Or.inl hx)

theorem inflation_contains_pair (hZF : ZFModel E) {b a x y : M}
    (hb : IsInflation E b a) (hx : E x a) (hy : E y a) :
    E (orderedPair hZF x y) b := by
  apply (hb _).mpr
  right
  intro u hu z hz
  rcases (mem_orderedPair hZF u x y).mp hu with hu | hu
  · subst u
    exact (mem_singleton hZF z x).mp hz ▸ hx
  · subst u
    rcases (mem_pair hZF z x y).mp hz with hz | hz
    · exact hz.symm ▸ hx
    · exact hz.symm ▸ hy

def Run (E : M → M → Prop) (f n A zero : M) : Prop :=
  ∃ d : M, IsSuccessor E d n ∧ IsFunctionOn E f d ∧ Rel E f zero A ∧
    ∀ i j x y : M, IsSuccessor E j i → Rel E f i x → Rel E f j y →
      IsInflation E y x

/-- Slots `[f,n,A,zero]`; after the four transition binders and the domain
binder the context is `[y,x,j,i,d,f,n,A,zero]`. -/
def runFormula : Formula 4 :=
  ((successorAt 0 2).and ((functionOnAt 1 0).and
    ((relAt 1 4 3).and
      (.all (.all (.all (.all ((successorAt 2 3).implies
        ((relAt 5 3 1).implies ((relAt 5 2 0).implies (inflationAt 0 1))))))))))).exists_

@[simp] theorem realize_runFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E runFormula env ↔ Run E (env 0) (env 1) (env 2) (env 3) := by
  simp only [runFormula, realize_exists, realize_and, realize_successorAt,
    realize_functionOnAt, realize_relAt, Realize, realize_inflationAt, Run]
  rfl

def runAt {n : ℕ} (f k A z : Fin n) : Formula n :=
  runFormula.rename (Fin.cases f (Fin.cases k (binaryVars A z)))

@[simp] theorem realize_runAt (E : M → M → Prop) {n : ℕ}
    (f k A z : Fin n) (env : Fin n → M) :
    Realize E (runAt f k A z) env ↔ Run E (env f) (env k) (env A) (env z) := by
  simp only [runAt, realize_rename, realize_runFormula]
  rfl

theorem run_iff (hZF : ZFModel E) (f n A : M) :
    Run E f n A (empty hZF) ↔
      IsFunctionOn E f (succ hZF n) ∧ Rel E f (empty hZF) A ∧
        ∀ i j x y : M, IsSuccessor E j i → Rel E f i x → Rel E f j y →
          IsInflation E y x := by
  constructor
  · rintro ⟨d, hd, hf, hz, hs⟩
    exact ⟨(isSuccessor_iff hZF d n).mp hd ▸ hf, hz, hs⟩
  · rintro ⟨hf, hz, hs⟩
    exact ⟨succ hZF n, (isSuccessor_iff hZF _ _).mpr rfl, hf, hz, hs⟩

theorem run_zero (hZF : ZFModel E) (A : M) :
    Run E (update hZF (empty hZF) (empty hZF) A) (empty hZF) A (empty hZF) := by
  apply (run_iff hZF _ _ A).mpr
  refine ⟨functionOn_update hZF (functionOn_of_function (isFunction_empty hZF A))
    (mem_empty hZF _), rel_update_at hZF _ _ A, ?_⟩
  intro i j x y hij hi hj
  have hi0 : i = empty hZF := by
    rcases (rel_update hZF _ _ _ _ _).mp hi with h | h
    · exact False.elim (not_rel_empty hZF i x h)
    · exact h.1
  have hj0 : j = empty hZF := by
    rcases (rel_update hZF _ _ _ _ _).mp hj with h | h
    · exact False.elim (not_rel_empty hZF j y h)
    · exact h.1
  have hmem : E i j := (hij i).mpr (Or.inr rfl)
  exact False.elim (mem_empty hZF i (hj0 ▸ hmem))

theorem run_extend (hZF : ZFModel E) {f n A : M}
    (hn : E n (omega hZF)) (hf : Run E f n A (empty hZF)) :
    ∃ g : M, Run E g (succ hZF n) A (empty hZF) := by
  have hf' := (run_iff hZF f n A).mp hf
  obtain ⟨v, hnv⟩ := hf'.1.2.2 n ((mem_succ hZF n n).mpr (Or.inr rfl))
  let g := update hZF f (succ hZF n) (inflate hZF v)
  have hg : IsFunctionOn E g (succ hZF (succ hZF n)) :=
    functionOn_update hZF hf'.1 (not_mem_self hZF _)
  refine ⟨g, (run_iff hZF g _ A).mpr ⟨hg, ?_, ?_⟩⟩
  · exact rel_mono (update_extends hZF f _ _) hf'.2.1
  · intro i j x y hij hix hjy
    have hjdom := functionOn_typed hZF hg hjy
    have hi_mem_j : E i j := (hij i).mpr (Or.inr rfl)
    rcases (mem_succ hZF j (succ hZF n)).mp hjdom with hjold | hjnew
    · have hiold : E i (succ hZF n) :=
        (isOrdinal_succ hZF (natural_isOrdinal hZF hn)).1 j hjold i hi_mem_j
      have hixold : Rel E f i x := by
        rcases (rel_update hZF f _ _ i x).mp hix with h | ⟨h, _⟩
        · exact h
        · exact False.elim (not_mem_self hZF _ (h ▸ hiold))
      have hjyold : Rel E f j y := by
        rcases (rel_update hZF f _ _ j y).mp hjy with h | ⟨h, _⟩
        · exact h
        · exact False.elim (not_mem_self hZF _ (h ▸ hjold))
      exact hf'.2.2 i j x y hij hixold hjyold
    · subst j
      have hni : n = i := ordinal_succ_injective hZF (natural_isOrdinal hZF hn)
        ((isSuccessor_iff hZF _ i).mp hij)
      subst i
      have hxv : x = v := hg.2.1 n x v hix (rel_mono (update_extends hZF f _ _) hnv)
      have hy : y = inflate hZF v := hg.2.1 _ y _ hjy (rel_update_at hZF f _ _)
      subst x
      subst y
      exact isInflation_inflate hZF v

def hasRunFormula : Formula 3 := (runAt 0 1 2 3).exists_

@[simp] theorem realize_hasRunFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E hasRunFormula env ↔ ∃ f : M, Run E f (env 0) (env 1) (env 2) := by
  simp only [hasRunFormula, realize_exists, realize_runAt]
  rfl

theorem exists_run (hZF : ZFModel E) (A : M) {n : M} (hn : E n (omega hZF)) :
    ∃ f : M, Run E f n A (empty hZF) := by
  let params : Fin 2 → M := params2 A (empty hZF)
  have h := omega_induction hZF hasRunFormula params ?_ ?_
  · exact (realize_hasRunFormula E _).mp (h n hn)
  · exact (realize_hasRunFormula E _).mpr ⟨_, run_zero hZF A⟩
  · intro k hk hrun
    obtain ⟨f, hf⟩ := (realize_hasRunFormula E _).mp hrun
    exact (realize_hasRunFormula E _).mpr (run_extend hZF hk hf)

def agreementFormula : Formula 3 :=
  .all (.all ((relAt 3 2 1).implies ((relAt 4 2 0).implies (Formula.equal 1 0))))

@[simp] theorem realize_agreementFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E agreementFormula env ↔
      ∀ x y : M, Rel E (env 1) (env 0) x → Rel E (env 2) (env 0) y → x = y := by
  simp only [agreementFormula, Realize, realize_relAt]
  rfl

theorem runs_agree (hZF : ZFModel E) {f g n m A : M}
    (hn : E n (omega hZF)) (hm : E m (omega hZF))
    (hf : Run E f n A (empty hZF)) (hg : Run E g m A (empty hZF)) :
    ∀ i : M, E i (omega hZF) → ∀ x y : M, Rel E f i x → Rel E g i y → x = y := by
  have hf' := (run_iff hZF f n A).mp hf
  have hg' := (run_iff hZF g m A).mp hg
  let params : Fin 2 → M := params2 f g
  have h := omega_induction hZF agreementFormula params ?_ ?_
  · intro i hi
    exact (realize_agreementFormula E _).mp (h i hi)
  · apply (realize_agreementFormula E _).mpr
    intro x y hx hy
    exact (hf'.1.2.1 _ x A hx hf'.2.1).trans (hg'.1.2.1 _ y A hy hg'.2.1).symm
  · intro i _ ih
    apply (realize_agreementFormula E _).mpr
    intro x y hx hy
    have hi_f : E i (succ hZF n) :=
      (isOrdinal_succ hZF (natural_isOrdinal hZF hn)).1 _
        (functionOn_typed hZF hf'.1 hx) i ((mem_succ hZF i i).mpr (Or.inr rfl))
    have hi_g : E i (succ hZF m) :=
      (isOrdinal_succ hZF (natural_isOrdinal hZF hm)).1 _
        (functionOn_typed hZF hg'.1 hy) i ((mem_succ hZF i i).mpr (Or.inr rfl))
    obtain ⟨a, hia⟩ := hf'.1.2.2 i hi_f
    obtain ⟨b, hib⟩ := hg'.1.2.2 i hi_g
    have hab := (realize_agreementFormula E _).mp ih a b hia hib
    subst b
    exact inflation_unique hZF
      (hf'.2.2 i _ a x (fun z => mem_succ hZF z i) hia hx)
      (hg'.2.2 i _ a y (fun z => mem_succ hZF z i) hib hy)

def Nth (E : M → M → Prop) (n y A zero : M) : Prop :=
  ∃ f : M, Run E f n A zero ∧ Rel E f n y

/-- Slots `[n,value,initial,zero]`. -/
def nthFormula : Formula 4 := ((runAt 0 1 3 4).and (relAt 0 1 2)).exists_

@[simp] theorem realize_nthFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E nthFormula env ↔ Nth E (env 0) (env 1) (env 2) (env 3) := by
  simp only [nthFormula, realize_exists, realize_and, realize_runAt, realize_relAt, Nth]
  rfl

theorem exists_unique_nth (hZF : ZFModel E) (A : M) {n : M}
    (hn : E n (omega hZF)) : ∃! y : M, Nth E n y A (empty hZF) := by
  obtain ⟨f, hf⟩ := exists_run hZF A hn
  obtain ⟨y, hny⟩ := ((run_iff hZF f n A).mp hf).1.2.2 n
    ((mem_succ hZF n n).mpr (Or.inr rfl))
  refine ⟨y, ⟨f, hf, hny⟩, ?_⟩
  rintro z ⟨g, hg, hnz⟩
  exact runs_agree hZF hn hn hg hf n hn z y hnz hny

theorem nth_unique (hZF : ZFModel E) {A n x y : M}
    (hn : E n (omega hZF)) (hx : Nth E n x A (empty hZF))
    (hy : Nth E n y A (empty hZF)) : x = y := by
  obtain ⟨z, _, hu⟩ := exists_unique_nth hZF A hn
  exact (hu x hx).trans (hu y hy).symm

theorem nth_zero (hZF : ZFModel E) (A : M) :
    Nth E (empty hZF) A A (empty hZF) :=
  ⟨_, run_zero hZF A, rel_update_at hZF _ _ A⟩

theorem nth_successor (hZF : ZFModel E) {A n x : M}
    (hn : E n (omega hZF)) (hx : Nth E n x A (empty hZF)) :
    Nth E (succ hZF n) (inflate hZF x) A (empty hZF) := by
  obtain ⟨f, hf, hnx⟩ := hx
  obtain ⟨g, hg⟩ := exists_run hZF A (succ_mem_omega hZF hn)
  have hg' := (run_iff hZF g (succ hZF n) A).mp hg
  obtain ⟨y, hsy⟩ := hg'.1.2.2 (succ hZF n)
    ((mem_succ hZF _ _).mpr (Or.inr rfl))
  obtain ⟨a, hna⟩ := hg'.1.2.2 n
    ((mem_succ hZF _ _).mpr (Or.inl ((mem_succ hZF n n).mpr (Or.inr rfl))))
  have hxa := runs_agree hZF hn (succ_mem_omega hZF hn) hf hg n hn x a hnx hna
  subst a
  have hy : y = inflate hZF x := inflation_unique hZF
    (hg'.2.2 n _ x y (fun z => mem_succ hZF z n) hna hsy)
    (isInflation_inflate hZF x)
  exact ⟨g, hg, hy ▸ hsy⟩

/-- Replacement collects the unique stage values into an actual ground
set. No externally selected family of finite histories is used. -/
theorem exists_iteration_range (hZF : ZFModel E) (A : M) :
    ∃ R : M, ∀ y : M, E y R ↔
      ∃ n : M, E n (omega hZF) ∧ Nth E n y A (empty hZF) := by
  let params : Fin 2 → M := params2 A (empty hZF)
  have htotal : ∀ n : M, E n (omega hZF) → ∃! y : M,
      Realize E nthFormula (extend n (extend y params)) := by
    intro n hn
    obtain ⟨y, hy, hu⟩ := exists_unique_nth hZF A hn
    exact ⟨y, (realize_nthFormula E _).mpr hy,
      fun z hz => hu z ((realize_nthFormula E _).mp hz)⟩
  obtain ⟨R, hR⟩ := hZF.replacement 2 nthFormula params (omega hZF) htotal
  refine ⟨R, ?_⟩
  intro y
  rw [hR y]
  simp only [realize_nthFormula]
  rfl

end Boffa.InternalPairHull
