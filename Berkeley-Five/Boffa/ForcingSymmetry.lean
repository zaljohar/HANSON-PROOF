import Mathlib.Data.Set.Operations
import Boffa.ForcingTruth
import Mathlib.Order.Hom.Basic

/-!
# Forcing symmetry and the isomorphism between transported quotients

An order automorphism of conditions and a bijection of names preserving the
two atomic forcing relations preserve every recursively defined forcing
formula. Filters and their adequacy transport, and the name bijection induces
an actual membership isomorphism between the two generic quotient structures.

This proves the symmetry theorem from explicit atomic symmetry data. It does
not construct those data for the manuscript's internal name model, and does
not identify the two quotients with one fixed forcing extension.
-/

namespace Boffa.ForcingSymmetry

open MembershipLanguage ForcingSemantics GenericQuotient ForcingTruth

universe u v
variable {P : Type u} {Name : Type v} [Preorder P]

/-- The concrete condition and name maps together with their atomic laws. -/
structure Symmetry (F : AtomicForcing P Name) where
  condition : P ≃o P
  names : Name ≃ Name
  eqv_iff : ∀ p a b, F.eqv (condition p) (names a) (names b) ↔ F.eqv p a b
  member_iff : ∀ p a b,
    F.member (condition p) (names a) (names b) ↔ F.member p a b

variable {F : AtomicForcing P Name}

def Symmetry.symm (s : Symmetry F) : Symmetry F where
  condition := s.condition.symm
  names := s.names.symm
  eqv_iff := by
    intro p a b
    simpa using (s.eqv_iff (s.condition.symm p) (s.names.symm a) (s.names.symm b)).symm
  member_iff := by
    intro p a b
    simpa using (s.member_iff (s.condition.symm p) (s.names.symm a) (s.names.symm b)).symm

/-- Atomic symmetry extends to every standard formula by recursion. -/
theorem forces_iff (s : Symmetry F) (p : P) {n : ℕ}
    (a : Formula n) (env : Fin n → Name) :
    Forces F (s.condition p) a (fun i => s.names (env i)) ↔ Forces F p a env := by
  induction a generalizing p with
  | falsum => exact Iff.rfl
  | equal i j => exact s.eqv_iff p (env i) (env j)
  | member i j => exact s.member_iff p (env i) (env j)
  | implies a b iha ihb =>
      constructor
      · intro h q hqp hqa
        exact (ihb q env).mp
          (h (s.condition q) (s.condition.monotone hqp) ((iha q env).mpr hqa))
      · intro h q hqp hqa
        obtain ⟨r, rfl⟩ := s.condition.surjective q
        exact (ihb r env).mpr
          (h r (s.condition.le_iff_le.mp hqp) ((iha r env).mp hqa))
  | all a ih =>
      constructor
      · intro h x
        apply (ih p (extend x env)).mp
        simpa only [map_extend] using h (s.names x)
      · intro h y
        obtain ⟨x, rfl⟩ := s.names.surjective y
        simpa only [map_extend] using (ih p (extend x env)).mpr (h x)

theorem decision_iff (s : Symmetry F) (p : P) {n : ℕ}
    (a : Formula n) (env : Fin n → Name) :
    Decision F a (fun i => s.names (env i)) (s.condition p) ↔ Decision F a env p :=
  or_congr (forces_iff s p a env) (forces_iff s p a.neg env)

theorem universalTest_iff (s : Symmetry F) (p : P) {n : ℕ}
    (a : Formula (n + 1)) (env : Fin n → Name) :
    UniversalTest F a (fun i => s.names (env i)) (s.condition p) ↔
      UniversalTest F a env p := by
  constructor
  · rintro (hall | ⟨x, hx⟩)
    · exact Or.inl ((forces_iff s p (.all a) env).mp hall)
    · obtain ⟨y, rfl⟩ := s.names.surjective x
      refine Or.inr ⟨y, ?_⟩
      apply (forces_iff s p a.neg (extend y env)).mp
      simpa only [map_extend] using hx
  · rintro (hall | ⟨x, hx⟩)
    · exact Or.inl ((forces_iff s p (.all a) env).mpr hall)
    · refine Or.inr ⟨s.names x, ?_⟩
      simpa only [map_extend] using (forces_iff s p a.neg (extend x env)).mpr hx

/-- Image of the actual condition family under the order automorphism. -/
def transport (s : Symmetry F) (G : Set P) : Set P := s.condition '' G

theorem filter_transport (s : Symmetry F) (G : Set P) (hG : OrderFilter G) :
    OrderFilter (transport s G) where
  nonempty := by
    obtain ⟨p, hp⟩ := hG.nonempty
    exact ⟨s.condition p, p, hp, rfl⟩
  directed := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hrp, hrq⟩ := hG.directed p hp q hq
    exact ⟨s.condition r, ⟨r, hr, rfl⟩,
      s.condition.monotone hrp, s.condition.monotone hrq⟩
  upward := by
    rintro _ ⟨p, hp, rfl⟩ q hpq
    obtain ⟨r, rfl⟩ := s.condition.surjective q
    exact ⟨r, hG.upward p hp r (s.condition.le_iff_le.mp hpq), rfl⟩

/-- Adequacy transports because the required tests transform formula by
formula, and every target valuation has a preimage name valuation. -/
theorem adequate_transport (s : Symmetry F) (G : Set P) (hG : Adequate F G) :
    Adequate F (transport s G) where
  decision := by
    intro n a env
    obtain ⟨p, hp, hdec⟩ := hG.decision a (fun i => s.names.symm (env i))
    refine ⟨s.condition p, ⟨p, hp, rfl⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using
      (decision_iff s p a (fun i => s.names.symm (env i))).mpr hdec
  universal := by
    intro n a env
    obtain ⟨p, hp, htest⟩ := hG.universal a (fun i => s.names.symm (env i))
    refine ⟨s.condition p, ⟨p, hp, rfl⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using
      (universalTest_iff s p a (fun i => s.names.symm (env i))).mpr htest

theorem eqG_transport_iff (s : Symmetry F) (G : Set P) (a b : Name) :
    EqG F (transport s G) (s.names a) (s.names b) ↔ EqG F G a b := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, heq⟩
    exact ⟨p, hp, (s.eqv_iff p a b).mp heq⟩
  · rintro ⟨p, hp, heq⟩
    exact ⟨s.condition p, ⟨p, hp, rfl⟩, (s.eqv_iff p a b).mpr heq⟩

theorem memG_transport_iff (s : Symmetry F) (G : Set P) (a b : Name) :
    MemG F (transport s G) (s.names a) (s.names b) ↔ MemG F G a b := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hmem⟩
    exact ⟨p, hp, (s.member_iff p a b).mp hmem⟩
  · rintro ⟨p, hp, hmem⟩
    exact ⟨s.condition p, ⟨p, hp, rfl⟩, (s.member_iff p a b).mpr hmem⟩

/-- The actual quotient map induced by the name bijection. -/
def quotientMap (s : Symmetry F) (G : Set P) (hG : OrderFilter G) :
    Carrier F G hG → Carrier F (transport s G) (filter_transport s G hG) :=
  Quotient.map s.names (fun a b hab => (eqG_transport_iff s G a b).mpr hab)

/-- The inverse quotient map is also well-defined, by atomic equality
reflection. It is not merely a chosen inverse on an assumed bijection. -/
def quotientInverse (s : Symmetry F) (G : Set P) (hG : OrderFilter G) :
    Carrier F (transport s G) (filter_transport s G hG) → Carrier F G hG :=
  Quotient.map s.names.symm (by
    intro a b hab
    apply (eqG_transport_iff s G (s.names.symm a) (s.names.symm b)).mp
    change EqG F (transport s G) a b at hab
    simpa only [Equiv.apply_symm_apply] using hab)

theorem quotient_left_inverse (s : Symmetry F) (G : Set P) (hG : OrderFilter G) :
    Function.LeftInverse (quotientInverse s G hG) (quotientMap s G hG) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  change nameClass F G hG (s.names.symm (s.names a)) = nameClass F G hG a
  rw [Equiv.symm_apply_apply]

theorem quotient_right_inverse (s : Symmetry F) (G : Set P) (hG : OrderFilter G) :
    Function.RightInverse (quotientInverse s G hG) (quotientMap s G hG) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  change nameClass F (transport s G) (filter_transport s G hG) (s.names (s.names.symm a)) =
    nameClass F (transport s G) (filter_transport s G hG) a
  rw [Equiv.apply_symm_apply]

def quotientEquiv (s : Symmetry F) (G : Set P) (hG : OrderFilter G) :
    Carrier F G hG ≃ Carrier F (transport s G) (filter_transport s G hG) where
  toFun := quotientMap s G hG
  invFun := quotientInverse s G hG
  left_inv := quotient_left_inverse s G hG
  right_inv := quotient_right_inverse s G hG

theorem quotientMap_mem_iff (s : Symmetry F) (G : Set P) (hG : OrderFilter G)
    (x y : Carrier F G hG) :
    relation F (transport s G) (filter_transport s G hG)
        (quotientMap s G hG x) (quotientMap s G hG y) ↔ relation F G hG x y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact memG_transport_iff s G a b

/-- A genuine membership isomorphism between two transported quotient
structures. It does not assert an automorphism of one fixed quotient. -/
def quotientIso (s : Symmetry F) (G : Set P) (hG : OrderFilter G) :
    MembershipIso (relation F G hG)
      (relation F (transport s G) (filter_transport s G hG)) where
  toEquiv := quotientEquiv s G hG
  map_mem := quotientMap_mem_iff s G hG

end Boffa.ForcingSymmetry
