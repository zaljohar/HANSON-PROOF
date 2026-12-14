import Boffa.GroundTruthSet
import Boffa.GroundGenericTransport

/-!
# Ground-domain pullbacks along definable name assignments

A first-order definition of a name assignment on a ground set yields an
actual ground set of its name codes by Replacement. The forcing translation
shows that equal codes have identical forcing behavior, so aliases require
no injectivity hypothesis. Separation then pulls the ground truth trace back
to an actual subset of the original ground domain.

All image, trace, and preimage objects are constructed from ZF's schemes.
The particular atomic name presentation, assignment graph, and simultaneous
decision/density remain explicit inputs. The manuscript's copied-tuple and
evaluator correspondence is not presumed or constructed in this module.
-/

namespace Boffa.GroundNameMap

open MembershipLanguage ForcingSemantics GenericQuotient ForcingTruth
open GroundPoset ForcingTranslation GroundTruthSet

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}

/-- The actual members of a ground object, with the structure's membership. -/
abbrev Domain (E : M → M → Prop) (D : M) := {x : M // E x D}

/-- A standard first-order graph assigning a unique represented name code
on the given ground domain. The formula's slots are input, output, parameters. -/
structure DefinableNames (nval : Name → M) {D : M} (τ : Domain E D → Name) where
  arity : ℕ
  graph : Formula (arity + 2)
  params : Fin arity → M
  graph_iff : ∀ (x : Domain E D) (y : M),
    Realize E graph (extend x.val (extend y params)) ↔ y = nval (τ x)

/-- Replacement constructs the image as an actual ground set. No image
collection or groundness field is required from the name assignment. -/
theorem exists_name_image (hZF : ZFModel E) {D : M}
    {nval : Name → M} {τ : Domain E D → Name} (dτ : DefinableNames nval τ) :
    ∃ A : M, ∀ y : M, E y A ↔ ∃ x : Domain E D, nval (τ x) = y := by
  have hfun : ∀ x : M, E x D →
      ∃! y : M, Realize E dτ.graph (extend x (extend y dτ.params)) := by
    intro x hx
    refine ⟨nval (τ ⟨x, hx⟩), (dτ.graph_iff ⟨x, hx⟩ _).mpr rfl, ?_⟩
    intro y hy
    exact (dτ.graph_iff ⟨x, hx⟩ y).mp hy
  obtain ⟨A, hA⟩ := hZF.replacement dτ.arity dτ.graph dτ.params D hfun
  refine ⟨A, ?_⟩
  intro y
  rw [hA y]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, ((dτ.graph_iff ⟨x, hx⟩ y).mp hxy).symm⟩
  · rintro ⟨x, hxy⟩
    exact ⟨x.val, x.property, (dτ.graph_iff x y).mpr hxy.symm⟩

/-- The reusable preimage formula denotes the actual inverse image along
this assignment on every element of the ground domain. -/
theorem DefinableNames.realize_preimage {D : M} {nval : Name → M}
    {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    (x : Domain E D) (T : M) :
    Realize E (GroundGenericTransport.preimageFormula dτ.graph)
      (extend x.val (extend T dτ.params)) ↔ E (nval (τ x)) T := by
  rw [GroundGenericTransport.realize_preimage]
  constructor
  · rintro ⟨y, hxy, hy⟩
    exact ((dτ.graph_iff x y).mp hxy) ▸ hy
  · intro h
    exact ⟨nval (τ x), (dτ.graph_iff x _).mpr rfl, h⟩

/-- Separation constructs the ground preimage of any ground set of codes,
as a subset of the original domain. -/
theorem exists_preimage (hZF : ZFModel E) {D : M}
    {nval : Name → M} {τ : Domain E D → Name}
    (dτ : DefinableNames nval τ) (T : M) :
    ∃ Y : M, Subset E Y D ∧
      ∀ x : Domain E D, E x.val Y ↔ E (nval (τ x)) T := by
  obtain ⟨Y, hY⟩ := hZF.separation (dτ.arity + 1)
    (GroundGenericTransport.preimageFormula dτ.graph) (extend T dτ.params) D
  refine ⟨Y, ?_, ?_⟩
  · intro x hx
    exact ((hY x).mp hx).1
  · intro x
    exact (hY x.val).trans
      ((and_iff_right x.property).trans (dτ.realize_preimage x T))

variable {S : Poset E} {k : ℕ} {L : Language k} {params : Fin k → M}
variable {F : AtomicForcing (Condition S) Name} {nval : Name → M}

/-- Equal ground codes give equal forcing truth by the actual compiler's
correctness, without assuming that the name representation is injective. -/
theorem forces_code_congr (R : Representation L E params F Subtype.val nval)
    (p : Condition S) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    {x y : Name} (hxy : nval x = nval y) :
    Forces F p a (extend x env) ↔ Forces F p a (extend y env) := by
  have henv : (fun i => nval (extend x env i)) =
      (fun i => nval (extend y env i)) := by
    rw [map_extend, map_extend, hxy]
  rw [← realize_translate R p a (extend x env),
    ← realize_translate R p a (extend y env), henv]

theorem decision_code_congr (R : Representation L E params F Subtype.val nval)
    (p : Condition S) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    {x y : Name} (hxy : nval x = nval y) :
    Decision F a (extend x env) p ↔ Decision F a (extend y env) p :=
  or_congr (forces_code_congr R p a env hxy) (forces_code_congr R p a.neg env hxy)

/-- Decisions on the assigned names imply decisions on every name whose
code lies in their constructed image. Aliases are handled by code congruence. -/
theorem simultaneous_on_image (R : Representation L E params F Subtype.val nval)
    {D : M} (τ : Domain E D → Name) (A : M)
    (hA : ∀ y : M, E y A ↔ ∃ x : Domain E D, nval (τ x) = y)
    (p : Condition S) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (hdec : ∀ x : Domain E D, Decision F a (extend (τ x) env) p) :
    Simultaneous F nval A a env p := by
  intro y hy
  obtain ⟨x, hxy⟩ := (hA (nval y)).mp hy
  exact (decision_code_congr R p a env hxy).mp (hdec x)

/-- A pullback is an actual ground subset of the original domain, recording
forcing of the assigned-name instance. -/
def IsForcingPullback (F : AtomicForcing (Condition S) Name) (p : Condition S)
    {D : M} (τ : Domain E D → Name) {n : ℕ} (a : Formula (n + 1))
    (env : Fin n → Name) (Y : M) : Prop :=
  Subset E Y D ∧ ∀ x : Domain E D,
    E x.val Y ↔ Forces F p a (extend (τ x) env)

/-- Pulling a ground trace back along the definable assignment constructs
an actual ground-domain forcing pullback. -/
theorem exists_pullback_of_trace (hZF : ZFModel E) {D : M}
    {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    (p : Condition S) (A : M)
    (hBound : ∀ x : Domain E D, E (nval (τ x)) A)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (T : M) (hT : IsTrace F nval p A a env T) :
    ∃ Y : M, IsForcingPullback F p τ a env Y ∧
      ∀ x : Domain E D, E x.val Y ↔ E (nval (τ x)) T := by
  obtain ⟨Y, hsub, hpre⟩ := exists_preimage hZF dτ T
  refine ⟨Y, ⟨hsub, ?_⟩, hpre⟩
  intro x
  exact (hpre x).trans ((hT.2 (τ x)).trans (and_iff_right (hBound x)))

/-- A definable assignment and simultaneous decisions yield an actual
ground-domain pullback uniform in every ground-generic quotient through p.
Replacement constructs the image, Separation constructs the trace and its
preimage, and forcing-code congruence handles aliases. -/
theorem exists_uniform_ground_pullback (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    {D : M} {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    (p : Condition S) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (hdec : ∀ x : Domain E D, Decision F a (extend (τ x) env) p) :
    ∃ Y : M, IsForcingPullback F p τ a env Y ∧
      ∀ (G : Set (Condition S)) (hG : Generic S G), p ∈ G →
        ∀ x : Domain E D,
          (E x.val Y ↔ Realize (relation F G hG.filter) a
            (fun i => nameClass F G hG.filter (extend (τ x) env i))) := by
  obtain ⟨A, hA⟩ := exists_name_image hZF dτ
  have hBound : ∀ x : Domain E D, E (nval (τ x)) A :=
    fun x => (hA _).mpr ⟨x, rfl⟩
  have hSim := simultaneous_on_image R τ A hA p a env hdec
  obtain ⟨T, hT, hUniform⟩ := exists_uniform_ground_trace hZF R p A a env hSim
  obtain ⟨Y, hY, hpre⟩ := exists_pullback_of_trace hZF dτ p A hBound a env T hT
  refine ⟨Y, hY, ?_⟩
  intro G hG hpG x
  exact (hpre x).trans (hUniform G hG hpG (τ x) (hBound x)).symm

/-- The comparison claim is actually realized when the ground carrier is
externally countable. No name-type countability or injectivity is needed. -/
theorem exists_realized_ground_pullback [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    {D : M} {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    (p : Condition S) {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (hdec : ∀ x : Domain E D, Decision F a (extend (τ x) env) p) :
    ∃ (Y : M) (G : Set (Condition S)) (_hG : Generic S G),
      p ∈ G ∧ IsForcingPullback F p τ a env Y ∧
      ∀ (H : Set (Condition S)) (hH : Generic S H), p ∈ H →
        ∀ x : Domain E D,
          (E x.val Y ↔ Realize (relation F H hH.filter) a
            (fun i => nameClass F H hH.filter (extend (τ x) env i))) := by
  obtain ⟨Y, hY, hUniform⟩ := exists_uniform_ground_pullback hZF R dτ p a env hdec
  obtain ⟨G, hG, hpG⟩ := GroundPoset.exists_generic S p
  exact ⟨Y, G, hG, hpG, hY, hUniform⟩

/-- A prescribed ground generic meets the simultaneously deciding
predicate on the original domain. Replacement constructs the bounded image
needed to give that predicate a ground code; no trace is needed here. -/
theorem generic_meets_indexed_decisions (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    {D : M} {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (hdense : Dense (fun p : Condition S =>
      ∀ x : Domain E D, Decision F a (extend (τ x) env) p))
    (G : Set (Condition S)) (hG : Generic S G) :
    ∃ p ∈ G, ∀ x : Domain E D, Decision F a (extend (τ x) env) p := by
  obtain ⟨A, hA⟩ := exists_name_image hZF dτ
  have hDenseA : Dense (Simultaneous F nval A a env) := by
    intro p
    obtain ⟨q, hqp, hdec⟩ := hdense p
    exact ⟨q, hqp, simultaneous_on_image R τ A hA q a env hdec⟩
  obtain ⟨p, hpG, hdec⟩ := generic_meets_simultaneous hZF R A a env hDenseA G hG
  exact ⟨p, hpG, fun x => hdec (τ x) ((hA _).mpr ⟨x, rfl⟩)⟩

/-- For a prescribed original generic, density of indexed simultaneous
decisions gives a ground-domain pullback determined by one of its conditions.
The image and the code of the simultaneous predicate are both constructed. -/
theorem generic_has_uniform_ground_pullback (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    {D : M} {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (hdense : Dense (fun p : Condition S =>
      ∀ x : Domain E D, Decision F a (extend (τ x) env) p))
    (G : Set (Condition S)) (hG : Generic S G) :
    ∃ p ∈ G, ∃ Y : M, IsForcingPullback F p τ a env Y ∧
      ∀ (H : Set (Condition S)) (hH : Generic S H), p ∈ H →
        ∀ x : Domain E D,
          (E x.val Y ↔ Realize (relation F H hH.filter) a
            (fun i => nameClass F H hH.filter (extend (τ x) env i))) := by
  obtain ⟨A, hA⟩ := exists_name_image hZF dτ
  have hBound : ∀ x : Domain E D, E (nval (τ x)) A :=
    fun x => (hA _).mpr ⟨x, rfl⟩
  have hDenseA : Dense (Simultaneous F nval A a env) := by
    intro p
    obtain ⟨q, hqp, hdec⟩ := hdense p
    exact ⟨q, hqp, simultaneous_on_image R τ A hA q a env hdec⟩
  obtain ⟨p, hpG, T, hT, hUniform⟩ :=
    generic_has_uniform_ground_trace hZF R A a env hDenseA G hG
  obtain ⟨Y, hY, hpre⟩ := exists_pullback_of_trace hZF dτ p A hBound a env T hT
  refine ⟨p, hpG, Y, hY, ?_⟩
  intro H hH hpH x
  exact (hpre x).trans (hUniform H hH hpH (τ x) (hBound x)).symm

end Boffa.GroundNameMap
