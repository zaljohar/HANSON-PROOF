import Boffa.InternalChoice
import Boffa.InternalOrdinals
import Boffa.InternalRelationOperations
import Boffa.InternalUnboundedFunctions

/-!
# Internal Choice from actual ordinal-indexed covers

An actual functional relation with an ordinal set of indices can select
from every nonempty represented subset of its image. The least suitable
index is first-order definable and unique, so Separation constructs an
actual choice-function graph. No Choice axiom or external well-ordering is
used in this implication.
-/

namespace Boffa.InternalOrdinalChoice

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOrdinals InternalChoice

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The value at this index belongs to the supplied set. -/
def Hits (E : M → M → Prop) (f s i : M) : Prop :=
  ∃ x : M, Rel E f i x ∧ E x s

/-- Slots `[i,f,s]`. -/
def hitsFormula : Formula 3 :=
  ((relAt 2 1 0).and (Formula.member 0 3)).exists_

@[simp] theorem realize_hitsFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E hitsFormula env ↔ Hits E (env 1) (env 2) (env 0) := by
  simp only [hitsFormula, realize_exists, realize_and, realize_relAt, Realize, Hits]
  rfl

def hitsAt {n : ℕ} (i f s : Fin n) : Formula n :=
  hitsFormula.rename (ternaryVars i f s)

@[simp] theorem realize_hitsAt (E : M → M → Prop) {n : ℕ}
    (i f s : Fin n) (env : Fin n → M) :
    Realize E (hitsAt i f s) env ↔ Hits E (env f) (env s) (env i) := by
  simp only [hitsAt, realize_rename, realize_hitsFormula]
  rfl

def IsLeastIndex (E : M → M → Prop) (f I s i : M) : Prop :=
  E i I ∧ Hits E f s i ∧ ∀ j : M, E j I → Hits E f s j → ¬ E j i

/-- Slots `[i,f,I,s]`. -/
def leastIndexFormula : Formula 4 :=
  (Formula.member 0 2).and ((hitsAt 0 1 3).and
    (.all ((Formula.member 0 3).implies ((hitsAt 0 2 4).implies (Formula.member 0 1).neg))))

@[simp] theorem realize_leastIndexFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E leastIndexFormula env ↔ IsLeastIndex E (env 1) (env 2) (env 3) (env 0) := by
  simp only [leastIndexFormula, realize_and, realize_hitsAt, realize_neg,
    Realize, IsLeastIndex]
  rfl

def fourVars {n : ℕ} (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

def leastIndexAt {n : ℕ} (i f I s : Fin n) : Formula n :=
  leastIndexFormula.rename (fourVars i f I s)

@[simp] theorem realize_leastIndexAt (E : M → M → Prop) {n : ℕ}
    (i f I s : Fin n) (env : Fin n → M) :
    Realize E (leastIndexAt i f I s) env ↔
      IsLeastIndex E (env f) (env I) (env s) (env i) := by
  simp only [leastIndexAt, realize_rename, realize_leastIndexFormula]
  rfl

/-- The unique value at the least index hitting s. -/
def Chosen (E : M → M → Prop) (f I s x : M) : Prop :=
  ∃ i : M, IsLeastIndex E f I s i ∧ Rel E f i x

/-- Slots `[s,x,f,I]`. -/
def chosenFormula : Formula 4 :=
  ((leastIndexAt 0 3 4 1).and (relAt 3 0 2)).exists_

@[simp] theorem realize_chosenFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E chosenFormula env ↔ Chosen E (env 2) (env 3) (env 0) (env 1) := by
  simp only [chosenFormula, realize_exists, realize_and, realize_leastIndexAt,
    realize_relAt, Chosen]
  rfl

theorem leastIndex_unique {f I s i j : M} (hI : IsOrdinal E I)
    (hi : IsLeastIndex E f I s i) (hj : IsLeastIndex E f I s j) : i = j := by
  rcases hI.2.2 i hi.1 j hj.1 with hij | hij | hji
  · exact False.elim (hj.2.2 i hi.1 hi.2.1 hij)
  · exact hij
  · exact False.elim (hi.2.2 j hj.1 hj.2.1 hji)

theorem exists_leastIndex (hZF : ZFModel E) {f I s : M} (hI : IsOrdinal E I)
    (h : ∃ i : M, E i I ∧ Hits E f s i) : ∃ i : M, IsLeastIndex E f I s i := by
  have hh : ∃ i : M, E i I ∧ Realize E hitsFormula (extend i (params2 f s)) := by
    obtain ⟨i, hi, hh⟩ := h
    exact ⟨i, hi, (realize_hitsFormula E _).mpr hh⟩
  obtain ⟨i, hi, _⟩ := definable_min hZF I hI hitsFormula (params2 f s) hh
  refine ⟨i, hi.1, (realize_hitsFormula E _).mp hi.2.1, ?_⟩
  intro j hj hh
  exact hi.2.2 j hj ((realize_hitsFormula E _).mpr hh)

theorem chosen_mem {f I s x : M} (hf : IsFunctional E f) (hx : Chosen E f I s x) : E x s := by
  obtain ⟨i, hi, hix⟩ := hx
  obtain ⟨y, hiy, hys⟩ := hi.2.1
  exact (hf i x y hix hiy).symm ▸ hys

theorem chosen_unique {f I s x y : M} (hI : IsOrdinal E I) (hf : IsFunctional E f)
    (hx : Chosen E f I s x) (hy : Chosen E f I s y) : x = y := by
  obtain ⟨i, hi, hix⟩ := hx
  obtain ⟨j, hj, hjy⟩ := hy
  have hij := leastIndex_unique hI hi hj
  subst j
  exact hf i x y hix hjy

/-- One actual ordinal-indexed functional cover of the union of a family
suffices to construct an actual choice function for the whole family. -/
theorem exists_choiceFunction_of_cover (hZF : ZFModel E) {C I f : M}
    (hC : NonemptyFamily E C) (hI : IsOrdinal E I) (hf : IsFunctional E f)
    (hcover : ∀ x : M, E x (union hZF C) → ∃ i : M, E i I ∧ Rel E f i x) :
    ∃ g : M, IsChoiceFunction E g C := by
  have hchosen : ∀ s : M, E s C → ∃ x : M, Chosen E f I s x := by
    intro s hs
    obtain ⟨x, hxs⟩ := hC s hs
    obtain ⟨i, hi, hix⟩ := hcover x ((mem_union hZF x C).mpr ⟨s, hs, hxs⟩)
    obtain ⟨j, hj⟩ := exists_leastIndex hZF hI ⟨i, hi, x, hix, hxs⟩
    obtain ⟨y, hjy, _⟩ := hj.2.1
    exact ⟨y, j, hj, hjy⟩
  let g := graph hZF chosenFormula (params2 f I) C (union hZF C)
  have hg : IsFunction E g C (union hZF C) := by
    apply graph_function hZF chosenFormula (params2 f I) C (union hZF C)
    · intro s x y _ _ _ hx hy
      exact chosen_unique hI hf ((realize_chosenFormula E _).mp hx)
        ((realize_chosenFormula E _).mp hy)
    · intro s hs
      obtain ⟨x, hx⟩ := hchosen s hs
      exact ⟨x, (mem_union hZF x C).mpr ⟨s, hs, chosen_mem hf hx⟩,
        (realize_chosenFormula E _).mpr hx⟩
  refine ⟨g, hg.1.2, ?_, hg.2⟩
  intro z hz
  obtain ⟨s, hs, x, _, hpair⟩ := hg.1.1 z hz
  have hrel : Rel E g s x := ⟨z, hpair, hz⟩
  have hch := ((rel_graph hZF chosenFormula (params2 f I) C (union hZF C) s x).mp hrel).2.2
  exact ⟨s, hs, x, chosen_mem hf ((realize_chosenFormula E _).mp hch), hpair⟩

/-- The cover premise concerns actual internal graphs and ordinals. A
concrete application must construct those covers, not postulate Choice. -/
theorem choice_of_ordinal_covers (hZF : ZFModel E)
    (hcover : ∀ A : M, ∃ I f : M, IsOrdinal E I ∧ IsFunctional E f ∧
      ∀ x : M, E x A → ∃ i : M, E i I ∧ Rel E f i x) : Choice E := by
  intro C hC
  obtain ⟨I, f, hI, hf, hcover⟩ := hcover (union hZF C)
  exact exists_choiceFunction_of_cover hZF hC hI hf hcover

end Boffa.InternalOrdinalChoice
