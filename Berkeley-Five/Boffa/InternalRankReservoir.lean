import Boffa.InternalCumulativeProperties
import Boffa.InternalOmegaSquared
import Boffa.InternalCardinality
import Boffa.InternalFiniteSequences

/-!
# The manuscript's actual rank reservoir and exact forcing cardinal

D is the actual internal cumulative stage V_(omega squared). The index
omega squared is the precise ordinal type of omega consecutive omega blocks.
The cardinal mu is defined by an actual bijection with D, and kappa is its
least larger initial ordinal. All these objects and the forcing witnesses
are constructed from ZFC; no enlarged surrogate reservoir is used.
-/

namespace Boffa.InternalRankReservoir

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalOmegaSquared InternalCumulativeHierarchy
  InternalCardinality InternalForcingCardinals InternalCardinals InternalChoice
  InternalPairClosedHull InternalFiniteSequences

universe u
variable {M : Type u} {E : M → M → Prop}

def IsReservoir (E : M → M → Prop) (D : M) : Prop :=
  ∃ δ : M, IsOmegaSquaredRaw E δ ∧ IsLevel E δ D

def reservoirFormula : Formula 1 :=
  ((omegaSquaredAt 0).and (levelAt 0 1)).exists_

@[simp] theorem realize_reservoirFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E reservoirFormula env ↔ IsReservoir E (env 0) := by
  simp only [reservoirFormula, realize_exists, realize_and,
    realize_omegaSquaredAt, realize_levelAt, IsReservoir]
  rfl

noncomputable def reservoir (hZF : ZFModel E) : M :=
  level hZF (omegaSquared hZF) (omegaSquared_isOrdinal hZF)

theorem reservoir_isLevel (hZF : ZFModel E) :
    IsLevel E (omegaSquared hZF) (reservoir hZF) :=
  isLevel_level hZF _ _

theorem isReservoir_reservoir (hZF : ZFModel E) : IsReservoir E (reservoir hZF) :=
  ⟨omegaSquared hZF,
    (omegaSquaredRaw_iff hZF _).mpr (isOmegaSquared_omegaSquared hZF),
    reservoir_isLevel hZF⟩

theorem isReservoir_iff_eq (hZF : ZFModel E) (D : M) :
    IsReservoir E D ↔ D = reservoir hZF := by
  constructor
  · rintro ⟨δ, hδ, hD⟩
    have heq := (isOmegaSquared_iff_eq hZF δ).mp ((omegaSquaredRaw_iff hZF δ).mp hδ)
    subst δ
    exact level_unique hZF hD (reservoir_isLevel hZF)
  · rintro rfl
    exact isReservoir_reservoir hZF

theorem exists_unique_reservoir (hZF : ZFModel E) : ∃! D : M, IsReservoir E D :=
  ⟨reservoir hZF, isReservoir_reservoir hZF,
    fun D hD => (isReservoir_iff_eq hZF D).mp hD⟩

theorem reservoir_transitive (hZF : ZFModel E) : Transitive E (reservoir hZF) :=
  isLevel_transitive hZF (reservoir_isLevel hZF)

theorem omega_subset_reservoir (hZF : ZFModel E) :
    Subset E (omega hZF) (reservoir hZF) :=
  omega_subset_level hZF (omegaSquared_isOrdinal hZF) (omega_subset_omegaSquared hZF)

theorem omega_mem_reservoir (hZF : ZFModel E) : E (omega hZF) (reservoir hZF) :=
  isLevel_contains_index hZF (reservoir_isLevel hZF) _ (omega_mem_omegaSquared hZF)

theorem empty_mem_reservoir (hZF : ZFModel E) : E (empty hZF) (reservoir hZF) :=
  omega_subset_reservoir hZF _ (empty_mem_omega hZF)

theorem reservoir_pairClosed (hZF : ZFModel E) : PairClosed E (reservoir hZF) :=
  isLevel_pairClosed hZF (reservoir_isLevel hZF) (omegaSquared_successorClosed hZF)

theorem reservoir_downward (hZF : ZFModel E) {x y : M}
    (hx : E x (reservoir hZF)) (hyx : Subset E y x) : E y (reservoir hZF) :=
  level_downward hZF (omegaSquared_isOrdinal hZF) hx hyx

theorem reservoir_singleton_mem (hZF : ZFModel E) {x : M}
    (hx : E x (reservoir hZF)) : E (singleton hZF x) (reservoir hZF) :=
  level_singleton_mem hZF (omegaSquared_isOrdinal hZF) (omegaSquared_successorClosed hZF) hx

theorem reservoir_binaryUnion_mem (hZF : ZFModel E) {x y : M}
    (hx : E x (reservoir hZF)) (hy : E y (reservoir hZF)) :
    E (binaryUnion hZF x y) (reservoir hZF) :=
  level_binaryUnion_mem hZF (omegaSquared_isOrdinal hZF)
    (omegaSquared_successorClosed hZF) hx hy

theorem reservoir_union_mem (hZF : ZFModel E) {x : M}
    (hx : E x (reservoir hZF)) : E (union hZF x) (reservoir hZF) :=
  level_union_mem hZF (omegaSquared_isOrdinal hZF) hx

theorem reservoir_power_mem (hZF : ZFModel E) {x : M}
    (hx : E x (reservoir hZF)) : E (power hZF x) (reservoir hZF) :=
  level_power_mem hZF (omegaSquared_isOrdinal hZF) (omegaSquared_successorClosed hZF) hx

/-- These are all model-internally finite tuples, including externally
nonstandard finite domains. The whole tuple set is an actual ground set. -/
theorem finiteSequences_subset_reservoir (hZF : ZFModel E) {A : M}
    (hA : Subset E A (reservoir hZF)) :
    Subset E (finiteSequences hZF A) (reservoir hZF) :=
  finiteSequences_subset_of_closed hZF hA (omega_subset_reservoir hZF)
    (empty_mem_reservoir hZF) (fun _ hx => reservoir_singleton_mem hZF hx)
    (reservoir_pairClosed hZF) (fun _ _ hx hy => reservoir_binaryUnion_mem hZF hx hy)

theorem finiteSequences_subset_reservoir_of_mem (hZF : ZFModel E) {A : M}
    (hA : E A (reservoir hZF)) :
    Subset E (finiteSequences hZF A) (reservoir hZF) :=
  finiteSequences_subset_reservoir hZF (reservoir_transitive hZF A hA)

noncomputable def mu (hZF : ZFModel E) (hAC : Choice E) : M :=
  cardinality hZF hAC (reservoir hZF)

noncomputable def kappa (hZF : ZFModel E) (hAC : Choice E) : M :=
  successorCardinality hZF hAC (reservoir hZF)

theorem mu_isCardinality (hZF : ZFModel E) (hAC : Choice E) :
    IsCardinality E (mu hZF hAC) (reservoir hZF) :=
  isCardinality_cardinality hZF hAC (reservoir hZF)

theorem kappa_isSuccessor (hZF : ZFModel E) (hAC : Choice E) :
    InternalSuccessorCardinals.IsSuccessorCardinal E (kappa hZF hAC) (mu hZF hAC) :=
  successorCardinality_isSuccessor hZF hAC (reservoir hZF)

theorem kappa_isCardinal (hZF : ZFModel E) (hAC : Choice E) :
    IsCardinal E (kappa hZF hAC) := (kappa_isSuccessor hZF hAC).2.1

def IsManuscriptKappa (E : M → M → Prop) (κ : M) : Prop :=
  ∃ D : M, IsReservoir E D ∧ IsCardinalSuccessorOf E κ D

def manuscriptKappaFormula : Formula 1 :=
  ((reservoirFormula.rename (unaryVars 0)).and
    (cardinalSuccessorFormula.rename (binaryVars 1 0))).exists_

@[simp] theorem realize_manuscriptKappaFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E manuscriptKappaFormula env ↔ IsManuscriptKappa E (env 0) := by
  simp only [manuscriptKappaFormula, realize_exists, realize_and, realize_rename,
    realize_reservoirFormula, realize_cardinalSuccessorFormula, IsManuscriptKappa]
  rfl

theorem kappa_isManuscriptKappa (hZF : ZFModel E) (hAC : Choice E) :
    IsManuscriptKappa E (kappa hZF hAC) :=
  ⟨reservoir hZF, isReservoir_reservoir hZF,
    isCardinalSuccessorOf_successorCardinality hZF hAC (reservoir hZF)⟩

theorem isManuscriptKappa_iff_eq (hZF : ZFModel E) (hAC : Choice E) (κ : M) :
    IsManuscriptKappa E κ ↔ κ = kappa hZF hAC := by
  constructor
  · rintro ⟨D, hD, hκ⟩
    have heq := (isReservoir_iff_eq hZF D).mp hD
    subst D
    exact (isCardinalSuccessorOf_iff_eq hZF hAC κ (reservoir hZF)).mp hκ
  · rintro rfl
    exact kappa_isManuscriptKappa hZF hAC

/-- All witnesses are constructed for precisely D=V_(omega squared),
mu=|D|, kappa=|D|^+, using actual bijective cardinality. -/
theorem exists_exact_witnesses (hZF : ZFModel E) (hAC : Choice E) :
    ∃ s e : M, Witnesses hZF (reservoir hZF) (kappa hZF hAC) (mu hZF hAC) s e :=
  exists_exact_witnesses_of_pairClosed hZF hAC
    (omega_subset_reservoir hZF) (reservoir_pairClosed hZF)

theorem exists_exact_witnesses_for_subset (hZF : ZFModel E) (hAC : Choice E) {X : M}
    (hX : Subset E X (reservoir hZF)) :
    ∃ s e : M, Witnesses hZF X (kappa hZF hAC) (mu hZF hAC) s e := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses hZF hAC
  obtain ⟨d, hd⟩ := injects_mono_domain hZF hX ⟨e, hw.2.2.2⟩
  exact ⟨s, d, hw.1, hw.2.1, hw.2.2.1, hd⟩

theorem exists_exact_witnesses_for_finiteSequences
    (hZF : ZFModel E) (hAC : Choice E) {A : M}
    (hA : Subset E A (reservoir hZF)) :
    ∃ s e : M, Witnesses hZF (finiteSequences hZF A)
      (kappa hZF hAC) (mu hZF hAC) s e :=
  exists_exact_witnesses_for_subset hZF hAC (finiteSequences_subset_reservoir hZF hA)

end Boffa.InternalRankReservoir
