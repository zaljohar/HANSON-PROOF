import Boffa.InternalConeNameComparison
import Boffa.InternalSetNameForcing

/-! The actual hereditary-name action along a ground cone isomorphism
preserves the forcing of every standard formula. Surjectivity of the
name action is only needed up to forced equality in the target cone. -/
namespace Boffa.InternalConeNameTransport

open MembershipLanguage InternalSetNames InternalNameAssignments InternalGroundCones
  InternalFunctionFormulas InternalFunctions InternalWellOrdering GroundPoset
  ForcingSemantics InternalSetNameForcing

universe u v
variable {M : Type u} {E : M → M → Prop}

/-- Forced equality of every parameter permits substitution in any
standard membership formula. -/
theorem forces_eqv_congr {P : Type u} {N : Type v} [Preorder P]
    (F : AtomicForcing P N) {n : ℕ} (φ : Formula n) (p : P) (x y : Fin n → N)
    (h : ∀ i, F.eqv p (x i) (y i)) : Forces F p φ x ↔ Forces F p φ y := by
  induction φ generalizing p with
  | falsum => rfl
  | equal i j =>
    change F.eqv p (x i) (x j) ↔ F.eqv p (y i) (y j)
    refine ⟨fun he => F.eqv_trans p _ _ _ (F.eqv_symm p _ _ (h i)) (F.eqv_trans p _ _ _ he (h j)),?_⟩
    exact fun he => F.eqv_trans p _ _ _ (h i)
      (F.eqv_trans p _ _ _ he (F.eqv_symm p _ _ (h j)))
  | member i j => exact F.member_congr p _ _ _ _ (h i) (h j)
  | implies a b iha ihb =>
    constructor
    · intro ht q hqp ha
      have hq i := F.eqv_mono hqp (h i)
      exact (ihb q x y hq).mp (ht q hqp ((iha q x y hq).mpr ha))
    · intro ht q hqp ha
      have hq i := F.eqv_mono hqp (h i)
      exact (ihb q x y hq).mpr (ht q hqp ((iha q x y hq).mp ha))
  | all a ih =>
    have ext (z : N) (i : Fin (_ + 1)) : F.eqv p (extend z x i) (extend z y i) :=
      Fin.cases (F.eqv_refl p z) (fun i => h i) i
    exact ⟨fun ht z => (ih p (extend z x) (extend z y) (ext z)).mp (ht z),
      fun ht z => (ih p (extend z x) (extend z y) (ext z)).mpr (ht z)⟩

noncomputable def mapName (hz : ZFModel E) {P : M} (F : M) (a : Name E P) : Name E P :=
  ⟨act hz P F a.val,act_isName hz F a.property⟩

theorem mapName_extend (hz : ZFModel E) {P : M} (F : M) {n : ℕ} (a : Name E P)
    (v : Fin n → Name E P) :
    (fun i => mapName hz F (extend a v i)) = extend (mapName hz F a) (fun i => mapName hz F (v i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

structure TransportData (E : M → M → Prop) (P r C D f g F H : M) : Prop where
  source : DownClosed E P r C
  target : DownClosed E P r D
  forward : IsConeIso E r C D f
  backward : IsConeIso E r D C g
  inverse : ∀ p q, Rel E g q p ↔ Rel E f p q
  spread : Spreads E P r f F
  reverseSpread : Spreads E P r g H

theorem forces_transport (hz : ZFModel E) (P : Poset E) {r C D f g F H : M}
    (horder : ∀ p q : Condition P, Rel E r p.val q.val ↔ p ≤ q)
    (data : TransportData E P.carrier r C D f g F H)
    {n : ℕ} (φ : Formula n) (p q : Condition P) (hpq : Rel E f p.val q.val)
    (v : Fin n → Name E P.carrier) :
    Forces (atomic hz P r horder) p φ v ↔
      Forces (atomic hz P r horder) q φ (fun i => mapName hz F (v i)) := by
  let AF := atomic hz P r horder
  have laws := OrderLaws.of_poset horder
  induction φ generalizing p q with
  | falsum => rfl
  | equal i j =>
    exact transport_eqv hz laws data.source data.target data.forward data.spread (v i).val
      _ _ _ _ _ (value_act hz F (v i).property) (value_act hz F (v j).property) hpq
  | member i j =>
    exact (atomic_member_iff hz P r horder p (v i) (v j)).trans
      ((transport_member hz laws data.source data.target data.forward data.spread hpq (v i).property
        (v j).property).trans
        (atomic_member_iff hz P r horder q (mapName hz F (v i)) (mapName hz F (v j))).symm)
  | implies a b iha ihb =>
    constructor
    · intro ht s hsq ha
      obtain ⟨t,htC,hts,htp⟩ := lower_backward hz data.target data.forward hpq s.property
        ((horder s q).mpr hsq)
      let tc : Condition P := ⟨t,data.source.sub t htC⟩
      exact (ihb tc s hts v).mp (ht tc ((horder tc p).mp htp) ((iha tc s hts v).mpr ha))
    · intro ht s hsp ha
      obtain ⟨t,htD,hst,htq⟩ := lower_forward hz data.source data.forward hpq s.property
        ((horder s p).mpr hsp)
      let tc : Condition P := ⟨t,data.target.sub t htD⟩
      exact (ihb s tc hst v).mpr (ht tc ((horder tc q).mp htq) ((iha s tc hst v).mp ha))
  | all a ih =>
    let mapped := fun i => mapName hz F (v i)
    constructor
    · intro ht y
      let x := mapName hz H y
      have h := (ih p q hpq (extend x v)).mp (ht x)
      rw [mapName_extend hz F x v] at h
      have hqD := (rel_typed hz data.forward.bijective.1.1.1.1 hpq).2
      have he : AF.eqv q y (mapName hz F x) :=
        roundTrip hz laws data.target data.source data.backward data.forward
          (fun q p => (data.inverse p q).symm) data.reverseSpread data.spread y.val
          _ _ _ (value_act hz H y.property) (value_act hz F x.property) hqD
      have hext (i : Fin (_ + 1)) : AF.eqv q (extend (mapName hz F x) mapped i) (extend y mapped i) :=
        Fin.cases (AF.eqv_symm _ _ _ he) (fun i => AF.eqv_refl q (mapped i)) i
      exact (forces_eqv_congr AF a q _ _ hext).mp h
    · intro ht x
      apply (ih p q hpq (extend x v)).mpr
      rw [mapName_extend hz F x v]
      exact ht (mapName hz F x)

end Boffa.InternalConeNameTransport
