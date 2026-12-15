import Mathlib.Data.Set.Operations
import Boffa.GroundPoset
import Boffa.FormulaOperations
import Mathlib.Order.Hom.Basic

/-!
# Ground genericity under definable condition automorphisms

An order automorphism of the represented conditions transports filters.
When its graph has a pure-membership definition with ground parameters,
Separation constructs a ground code for the preimage of every ground-coded
dense predicate. Thus its image transports ground genericity itself.

The preimage-code construction is proved here, not supplied as a closure
assumption. Definability of the particular condition automorphism remains
explicit input. No atomic forcing symmetry or external well-foundedness is
assumed, and no internal closure assertion is converted into ambient closure.
-/

namespace Boffa.GroundGenericTransport

open MembershipLanguage GroundPoset GenericQuotient ForcingSemantics

universe u v
variable {M : Type u} {E : M → M → Prop} {S : Poset E}

/-- A first-order graph definition of the condition map. The formula's
variables are the input, output, and then the displayed ground parameters. -/
structure DefinableMap (σ : Condition S ≃o Condition S) where
  arity : ℕ
  graph : Formula (arity + 2)
  params : Fin arity → M
  graph_iff : ∀ (p : Condition S) (y : M),
    Realize E graph (extend p.val (extend y params)) ↔ y = (σ p).val

/-- Under the new existential binder the context is `[y,x,D,params]`.
This map gives the graph formula its expected context `[x,y,params]`. -/
def preimageVariables (k : ℕ) : Fin (k + 2) → Fin (k + 3) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ))

/-- The actual formula `∃ y, graph(x,y) ∧ y ∈ D`. -/
def preimageFormula {k : ℕ} (graph : Formula (k + 2)) : Formula (k + 2) :=
  ((graph.rename (preimageVariables k)).and (.member 0 2)).exists_

theorem preimage_valuation {k : ℕ} (x y D : M) (params : Fin k → M) :
    (fun i => extend y (extend x (extend D params)) (preimageVariables k i)) =
      extend x (extend y params) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro l
      rfl

/-- Semantic correctness of the concrete preimage formula on all ground
objects, before restricting its input to a condition. -/
theorem realize_preimage {k : ℕ} (graph : Formula (k + 2))
    (x D : M) (params : Fin k → M) :
    Realize E (preimageFormula graph) (extend x (extend D params)) ↔
      ∃ y : M, Realize E graph (extend x (extend y params)) ∧ E y D := by
  simp only [preimageFormula, realize_exists, realize_and, realize_rename,
    preimage_valuation]
  rfl

/-- The preimage formula represents the actual map preimage on conditions. -/
theorem DefinableMap.realize_preimage {σ : Condition S ≃o Condition S}
    (hσ : DefinableMap σ) (p : Condition S) (D : M) :
    Realize E (preimageFormula hσ.graph) (extend p.val (extend D hσ.params)) ↔
      E (σ p).val D := by
  rw [GroundGenericTransport.realize_preimage]
  constructor
  · rintro ⟨y, hxy, hyD⟩
    exact ((hσ.graph_iff p y).mp hxy) ▸ hyD
  · intro h
    exact ⟨(σ p).val, (hσ.graph_iff p (σ p).val).mpr rfl, h⟩

/-- In the context `[x,y,carrier,params]`, assert `graph(y,x)` and that
`y` belongs to the condition carrier. The guard prevents the forward graph's
unconstrained behavior on nonconditions from defining spurious inverse values. -/
def inverseFormula {k : ℕ} (graph : Formula (k + 2)) : Formula (k + 3) :=
  (graph.rename (preimageVariables k)).and (.member 1 2)

theorem realize_inverse {k : ℕ} (graph : Formula (k + 2))
    (x y carrier : M) (params : Fin k → M) :
    Realize E (inverseFormula graph) (extend x (extend y (extend carrier params))) ↔
      Realize E graph (extend y (extend x params)) ∧ E y carrier := by
  simp only [inverseFormula, realize_and, realize_rename, preimage_valuation]
  rfl

/-- A definition of the inverse condition automorphism is constructed from
the original graph definition and the ground condition carrier. No separate
inverse-definability hypothesis is required. -/
def DefinableMap.symm {σ : Condition S ≃o Condition S}
    (hσ : DefinableMap σ) : DefinableMap σ.symm where
  arity := hσ.arity + 1
  graph := inverseFormula hσ.graph
  params := extend S.carrier hσ.params
  graph_iff := by
    intro p y
    rw [realize_inverse]
    constructor
    · rintro ⟨hgraph, hy⟩
      have hp : p = σ ⟨y, hy⟩ := Subtype.ext ((hσ.graph_iff ⟨y, hy⟩ p.val).mp hgraph)
      rw [hp]
      simp only [OrderIso.symm_apply_apply]
    · intro hy
      subst y
      refine ⟨?_, (σ.symm p).property⟩
      apply (hσ.graph_iff (σ.symm p) p.val).mpr
      simp only [OrderIso.apply_symm_apply]

/-- Separation constructs a ground-coded preimage, as a subset of the
represented condition set. This is not a supplied closure property. -/
theorem exists_preimage_code (hZF : ZFModel E)
    (σ : Condition S ≃o Condition S) (hσ : DefinableMap σ) (D : M) :
    ∃ D' : M, Subset E D' S.carrier ∧
      ∀ p : Condition S, E p.val D' ↔ E (σ p).val D := by
  obtain ⟨D', hraw, hcode⟩ := GroundPoset.exists_code_of_definable hZF S
    (preimageFormula hσ.graph) (extend D hσ.params)
    (fun p => E (σ p).val D) (fun p => (hσ.realize_preimage p D).symm)
  refine ⟨D', ?_, hcode⟩
  intro x hx
  exact ((hraw x).mp hx).1

/-- The inverse image of a dense predicate is dense under an order
automorphism. Both order reflection and surjectivity are actual map laws. -/
theorem preimage_dense (σ : Condition S ≃o Condition S) (D : M)
    (hD : DenseCode S D) : Dense (fun p : Condition S => E (σ p).val D) := by
  intro p
  obtain ⟨q, hqp, hqD⟩ := hD (σ p)
  refine ⟨σ.symm q, ?_, ?_⟩
  · simpa only [OrderIso.symm_apply_apply] using σ.symm.monotone hqp
  · simpa only [OrderIso.apply_symm_apply] using hqD

/-- The constructed preimage code is itself a dense ground code whenever
the original code is dense. -/
theorem exists_dense_preimage_code (hZF : ZFModel E)
    (σ : Condition S ≃o Condition S) (hσ : DefinableMap σ)
    (D : M) (hD : DenseCode S D) :
    ∃ D' : M, DenseCode S D' ∧ Subset E D' S.carrier ∧
      ∀ p : Condition S, E p.val D' ↔ E (σ p).val D := by
  obtain ⟨D', hsub, hcode⟩ := exists_preimage_code hZF σ hσ D
  refine ⟨D', ?_, hsub, hcode⟩
  intro p
  obtain ⟨q, hqp, hq⟩ := preimage_dense σ D hD p
  exact ⟨q, hqp, (hcode q).mpr hq⟩

/-- Order automorphisms carry actual filters to actual image filters. -/
theorem filter_image {P : Type v} [Preorder P] (σ : P ≃o P)
    (G : Set P) (hG : OrderFilter G) : OrderFilter (σ '' G) where
  nonempty := by
    obtain ⟨p, hp⟩ := hG.nonempty
    exact ⟨σ p, p, hp, rfl⟩
  directed := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hrp, hrq⟩ := hG.directed p hp q hq
    exact ⟨σ r, ⟨r, hr, rfl⟩, σ.monotone hrp, σ.monotone hrq⟩
  upward := by
    rintro _ ⟨p, hp, rfl⟩ q hpq
    obtain ⟨r, rfl⟩ := σ.surjective q
    exact ⟨r, hG.upward p hp r (σ.le_iff_le.mp hpq), rfl⟩

/-- A definable condition automorphism transports full ground genericity.
Ground-coded preimage closure is derived from Separation in this proof. -/
theorem generic_transport {G : Set (Condition S)} (hG : Generic S G)
    (hZF : ZFModel E) (σ : Condition S ≃o Condition S) (hσ : DefinableMap σ) :
    Generic S (σ '' G) where
  filter := filter_image σ G hG.filter
  meets := by
    intro D hD
    obtain ⟨D', hDense, _, hcode⟩ := exists_dense_preimage_code hZF σ hσ D hD
    obtain ⟨p, hpG, hpD'⟩ := hG.meets D' hDense
    exact ⟨σ p, ⟨p, hpG, rfl⟩, (hcode p).mp hpD'⟩

/-- A common extension of `p` and its image yields two actual ground-generic
comparison filters, both containing `p`, related by inverse transport. The
second filter's genericity follows from the constructed inverse definition
and ground preimage codes, not from a separately supplied comparison-filter
existence or code-closure hypothesis. -/
theorem exists_comparison_generics [Countable M] (hZF : ZFModel E)
    (σ : Condition S ≃o Condition S) (hσ : DefinableMap σ) (p : Condition S)
    (hcompatible : ∃ q : Condition S, q ≤ p ∧ q ≤ σ p) :
    ∃ G H : Set (Condition S), Generic S G ∧ Generic S H ∧
      H = σ.symm '' G ∧ p ∈ G ∧ p ∈ H := by
  obtain ⟨q, hqp, hqσp⟩ := hcompatible
  obtain ⟨G, hG, hqG⟩ := GroundPoset.exists_generic S q
  refine ⟨G, σ.symm '' G, hG, generic_transport hG hZF σ.symm hσ.symm, rfl,
    hG.filter.upward q hqG p hqp, ?_⟩
  exact ⟨σ p, hG.filter.upward q hqG (σ p) hqσp, σ.symm_apply_apply p⟩

end Boffa.GroundGenericTransport

namespace Boffa.GroundPoset

open MembershipLanguage GroundGenericTransport

universe u
variable {M : Type u} {E : M → M → Prop} {S : Poset E}

/-- Method form of ground-generic transport by a definable order automorphism. -/
theorem Generic.transport {G : Set (Condition S)} (hG : Generic S G)
    (hZF : ZFModel E) (σ : Condition S ≃o Condition S) (hσ : DefinableMap σ) :
    Generic S (σ '' G) := generic_transport hG hZF σ hσ

end Boffa.GroundPoset
