import Boffa.SetNameForcingLaws
import Boffa.ForcingTruth
import Boffa.FormulaOperations

/-!
# Elementary axioms in a quotient of the full set-name clauses

The recursive atomic clauses prove extensionality in every adequate generic
quotient. Actual empty and pairing names give their corresponding axioms.
The scope is these elementary axioms: no powerset, Infinity, Separation,
Replacement, Foundation, or full ZF assertion is supplied here.
-/

namespace Boffa.SetNameQuotientAxioms

open MembershipLanguage ForcingSemantics GenericQuotient ForcingTruth

universe u v
variable {P : Type u} {Name : Type v} [Preorder P]

/-- Derived conjunction is actual conjunction of the two forcing predicates. -/
theorem forces_and_iff (F : AtomicForcing P Name) {n : ℕ}
    (a b : Formula n) (env : Fin n → Name) (p : P) :
    Forces F p (a.and b) env ↔ Forces F p a env ∧ Forces F p b env := by
  classical
  constructor
  · intro h
    constructor
    · by_contra ha
      obtain ⟨q, hqp, hqa⟩ := (not_forces_iff F a env p).mp ha
      apply h q hqp
      intro r hrq hra
      exact (hqa r hrq hra).elim
    · by_contra hb
      obtain ⟨q, hqp, hqb⟩ := (not_forces_iff F b env p).mp hb
      apply h q hqp
      intro r hrq _
      exact forces_mono F hrq b.neg env hqb
  · rintro ⟨ha, hb⟩ q hqp hq
    have hna := hq q le_rfl (forces_mono F hqp a env ha)
    exact hna q le_rfl (forces_mono F hqp b env hb)

/-- A disjunction is forced exactly when its alternatives are dense below p. -/
theorem forces_or_iff (F : AtomicForcing P Name) {n : ℕ}
    (a b : Formula n) (env : Fin n → Name) (p : P) :
    Forces F p (a.or b) env ↔
      ∀ q : P, q ≤ p → ∃ r : P, r ≤ q ∧
        (Forces F r a env ∨ Forces F r b env) := by
  constructor
  · intro h q hqp
    obtain ⟨r, hrq, hr⟩ := decision_dense F a env q
    rcases hr with hra | hrn
    · exact ⟨r, hrq, Or.inl hra⟩
    · exact ⟨r, hrq, Or.inr (h r (hrq.trans hqp) hrn)⟩
  · intro h q hqp hqneg
    apply forces_stable F b env q
    intro r hrq
    obtain ⟨s, hsr, hs⟩ := h r (hrq.trans hqp)
    rcases hs with hsa | hsb
    · exact (hqneg s (hsr.trans hrq) hsa).elim
    · exact ⟨s, hsr, hsb⟩

/-- The biconditional holds at every stronger condition. -/
theorem forces_iff_iff (F : AtomicForcing P Name) {n : ℕ}
    (a b : Formula n) (env : Fin n → Name) (p : P) :
    Forces F p (a.iff b) env ↔
      ∀ q : P, q ≤ p → (Forces F q a env ↔ Forces F q b env) := by
  rw [Formula.iff, forces_and_iff]
  constructor
  · rintro ⟨hab, hba⟩ q hqp
    exact ⟨hab q hqp, hba q hqp⟩
  · intro h
    exact ⟨fun q hqp => (h q hqp).mp, fun q hqp => (h q hqp).mpr⟩

/-- Slots `[a,b]`: the two names have the same members. -/
def sameMembersFormula : Formula 2 :=
  .all ((Formula.member 0 1).iff (Formula.member 0 2))

@[simp] theorem realize_sameMembersFormula {X : Type*} (R : X → X → Prop)
    (env : Fin 2 → X) :
    Realize R sameMembersFormula env ↔ ∀ x : X, R x (env 0) ↔ R x (env 1) := by
  simp only [sameMembersFormula, Realize, realize_iff]
  rfl

/-- Actual member equivalence below one condition forces equality by the
recursive equality clause and the reflexivity of every attached child. -/
theorem eqv_of_members (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hrec : SetNameForcingLaws.SatisfiesRecursion occurs F.eqv)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    {p : P} {a b : Name}
    (h : ∀ c : Name, ∀ q : P, q ≤ p → (F.member q c a ↔ F.member q c b)) :
    F.eqv p a b := by
  apply (hrec p a b).mpr
  constructor
  · intro c s hcs q hqp hqs
    have hc := SetNameForcingLaws.member_of_occurs hrec hcs hqs (F.eqv_refl q c)
    exact (hmem q c b).mp ((h c q hqp).mp ((hmem q c a).mpr hc))
  · intro c s hcs q hqp hqs
    have hc := SetNameForcingLaws.member_of_occurs hrec hcs hqs (F.eqv_refl q c)
    exact (hmem q c a).mp ((h c q hqp).mpr ((hmem q c b).mpr hc))

theorem eqv_of_forces_sameMembers (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hrec : SetNameForcingLaws.SatisfiesRecursion occurs F.eqv)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (p : P) (env : Fin 2 → Name) (h : Forces F p sameMembersFormula env) :
    F.eqv p (env 0) (env 1) := by
  apply eqv_of_members F occurs hrec hmem
  intro c q hqp
  exact (forces_iff_iff F (Formula.member 0 1) (Formula.member 0 2)
    (extend c env) p).mp (h c) q hqp

/-- Extensionality holds on the entire quotient carrier, not only a named
subcollection. Surjectivity of nameClass handles every quotient object. -/
theorem quotient_extensionality (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hrec : SetNameForcingLaws.SatisfiesRecursion occurs F.eqv)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (G : Set P) (hG : OrderFilter G) (hAdeq : Adequate F G) :
    ∀ a b : Carrier F G hG,
      (∀ x : Carrier F G hG, relation F G hG x a ↔ relation F G hG x b) → a = b := by
  intro a b hab
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG a
  obtain ⟨b, rfl⟩ := nameClass_surjective F G hG b
  let env : Fin 2 → Name := extend a (extend b Fin.elim0)
  have hh : Realize (relation F G hG) sameMembersFormula
      (fun i => nameClass F G hG (env i)) := by
    exact (realize_sameMembersFormula _ _).mpr hab
  obtain ⟨p, hpG, hp⟩ := (truth F G hG hAdeq sameMembersFormula env).mp hh
  exact (nameClass_eq_iff F G hG a b).mpr
    ⟨p, hpG, eqv_of_forces_sameMembers F occurs hrec hmem p env hp⟩

/-- An occurrence-free name has no members under the dense-child clause. -/
theorem not_member_empty (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (e : Name) (he : ∀ c s, ¬ occurs c s e) (p : P) (a : Name) :
    ¬ F.member p a e := by
  intro h
  obtain ⟨_, _, c, s, hcs, _, _⟩ := (hmem p a e).mp h p le_rfl
  exact he c s hcs

theorem quotient_empty_set (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (e : Name) (he : ∀ c s, ¬ occurs c s e) (G : Set P) (hG : OrderFilter G) :
    ∃ z : Carrier F G hG, ∀ x : Carrier F G hG, ¬ relation F G hG x z := by
  refine ⟨nameClass F G hG e, ?_⟩
  intro x hx
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG x
  obtain ⟨p, _, hp⟩ := (relation_nameClass F G hG a e).mp hx
  exact not_member_empty F occurs hmem e he p a hp

/-- An all-condition pair name has exactly the dense equality disjunction
as its membership predicate. -/
theorem member_pair_iff (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (a b z : Name) (hz : ∀ c s, occurs c s z ↔ c = a ∨ c = b)
    (p : P) (x : Name) :
    F.member p x z ↔ ∀ q : P, q ≤ p → ∃ r : P, r ≤ q ∧
      (F.eqv r x a ∨ F.eqv r x b) := by
  rw [hmem p x z]
  constructor
  · intro h q hqp
    obtain ⟨r, hrq, c, s, hcs, _, hxc⟩ := h q hqp
    rcases (hz c s).mp hcs with rfl | rfl
    · exact ⟨r, hrq, Or.inl hxc⟩
    · exact ⟨r, hrq, Or.inr hxc⟩
  · intro h q hqp
    obtain ⟨r, hrq, hxr⟩ := h q hqp
    rcases hxr with hxa | hxb
    · exact ⟨r, hrq, a, r, (hz a r).mpr (Or.inl rfl), le_rfl, hxa⟩
    · exact ⟨r, hrq, b, r, (hz b r).mpr (Or.inr rfl), le_rfl, hxb⟩

/-- Slots `[a,b,z]`: z has exactly a and b as its members. -/
def pairMembershipFormula : Formula 3 :=
  .all ((Formula.member 0 3).iff ((Formula.equal 0 1).or (Formula.equal 0 2)))

@[simp] theorem realize_pairMembershipFormula {X : Type*} (R : X → X → Prop)
    (env : Fin 3 → X) :
    Realize R pairMembershipFormula env ↔
      ∀ x : X, R x (env 2) ↔ x = env 0 ∨ x = env 1 := by
  simp only [pairMembershipFormula, Realize, realize_iff, realize_or]
  rfl

theorem forces_pairMembership (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (a b z : Name) (hz : ∀ c s, occurs c s z ↔ c = a ∨ c = b) (p : P) :
    Forces F p pairMembershipFormula (extend a (extend b (extend z Fin.elim0))) := by
  intro x
  apply (forces_iff_iff F _ _ _ p).mpr
  intro q _
  have hh := forces_or_iff F (Formula.equal 0 1) (Formula.equal 0 2)
    (extend x (extend a (extend b (extend z Fin.elim0)))) q
  change Forces F q ((Formula.equal 0 1).or (Formula.equal 0 2))
    (extend x (extend a (extend b (extend z Fin.elim0)))) ↔
      ∀ t : P, t ≤ q → ∃ r : P, r ≤ t ∧ (F.eqv r x a ∨ F.eqv r x b) at hh
  exact (member_pair_iff F occurs hmem a b z hz q x).trans hh.symm

/-- Actual names realizing the displayed pair occurrence law establish
pairing for every object of the quotient. -/
theorem quotient_pairing (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (hpair : ∀ a b : Name, ∃ z : Name, ∀ c s, occurs c s z ↔ c = a ∨ c = b)
    (G : Set P) (hG : OrderFilter G) (hAdeq : Adequate F G) :
    ∀ a b : Carrier F G hG, ∃ z : Carrier F G hG,
      ∀ x : Carrier F G hG, relation F G hG x z ↔ x = a ∨ x = b := by
  intro a b
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG a
  obtain ⟨b, rfl⟩ := nameClass_surjective F G hG b
  obtain ⟨z, hz⟩ := hpair a b
  obtain ⟨p, hpG⟩ := hG.nonempty
  refine ⟨nameClass F G hG z, ?_⟩
  exact (realize_pairMembershipFormula _ _).mp
    (sound F G hG hAdeq pairMembershipFormula
      (extend a (extend b (extend z Fin.elim0))) hpG
      (forces_pairMembership F occurs hmem a b z hz p))

/-- The attached conditions in a union name are common strengthenings
of the outer and inner attachment conditions. -/
def UnionOccurrence (occurs : SetNameForcingLaws.Occurrence P Name)
    (a x : Name) (p : P) : Prop :=
  ∃ y : Name, ∃ s t : P, occurs y s a ∧ occurs x t y ∧ p ≤ s ∧ p ≤ t

/-- Union membership is the dense existential conjunction of the two
membership statements. All refinements remain actual forcing conditions. -/
theorem member_union_iff (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hrec : SetNameForcingLaws.SatisfiesRecursion occurs F.eqv)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (a z : Name) (hz : ∀ x p, occurs x p z ↔ UnionOccurrence occurs a x p)
    (p : P) (x : Name) :
    F.member p x z ↔ ∀ q : P, q ≤ p → ∃ r : P, r ≤ q ∧
      ∃ y : Name, F.member r y a ∧ F.member r x y := by
  constructor
  · intro h q hqp
    obtain ⟨r, hrq, c, s, hcs, hrs, hxc⟩ := (hmem p x z).mp h q hqp
    obtain ⟨y, t, v, hyt, hcv, hst, hsv⟩ := (hz c s).mp hcs
    have hya : F.member r y a := (hmem r y a).mpr
      (SetNameForcingLaws.member_of_occurs hrec hyt (hrs.trans hst) (F.eqv_refl r y))
    have hcy : F.member r c y := (hmem r c y).mpr
      (SetNameForcingLaws.member_of_occurs hrec hcv (hrs.trans hsv) (F.eqv_refl r c))
    exact ⟨r, hrq, y, hya, (F.member_congr r x y c y hxc (F.eqv_refl r y)).mpr hcy⟩
  · intro h
    apply (hmem p x z).mpr
    intro q hqp
    obtain ⟨r, hrq, y, hya, hxy⟩ := h q hqp
    obtain ⟨s, hsr, c, t, hct, hst, hyc⟩ := (hmem r y a).mp hya r le_rfl
    have hxc : F.member s x c :=
      (F.member_congr s x y x c (F.eqv_refl s x) hyc).mp (F.member_mono hsr hxy)
    obtain ⟨v, hvs, d, w, hdw, hvw, hxd⟩ := (hmem s x c).mp hxc s le_rfl
    refine ⟨v, (hvs.trans hsr).trans hrq, d, v, ?_, le_rfl, hxd⟩
    exact (hz d v).mpr ⟨c, t, w, hct, hdw, hvs.trans hst, hvw⟩

/-- Slots `[a,z]`: z is the union of a. -/
def unionMembershipFormula : Formula 2 :=
  .all ((Formula.member 0 2).iff
    (((Formula.member 0 2).and (Formula.member 1 0)).exists_))

@[simp] theorem realize_unionMembershipFormula {X : Type*} (R : X → X → Prop)
    (env : Fin 2 → X) :
    Realize R unionMembershipFormula env ↔
      ∀ x : X, R x (env 1) ↔ ∃ y : X, R y (env 0) ∧ R x y := by
  simp only [unionMembershipFormula, Realize, realize_iff, realize_exists, realize_and]
  rfl

theorem forces_unionMembership (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hrec : SetNameForcingLaws.SatisfiesRecursion occurs F.eqv)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (a z : Name) (hz : ∀ x p, occurs x p z ↔ UnionOccurrence occurs a x p) (p : P) :
    Forces F p unionMembershipFormula (extend a (extend z Fin.elim0)) := by
  intro x
  apply (forces_iff_iff F _ _ _ p).mpr
  intro q _
  have hh := forces_exists_iff F
    ((Formula.member 0 2).and (Formula.member 1 0))
    (extend x (extend a (extend z Fin.elim0))) q
  simp only [forces_and_iff] at hh
  change Forces F q (((Formula.member 0 2).and (Formula.member 1 0)).exists_)
    (extend x (extend a (extend z Fin.elim0))) ↔
      ∀ t : P, t ≤ q → ∃ r : P, r ≤ t ∧
        ∃ y : Name, F.member r y a ∧ F.member r x y at hh
  exact (member_union_iff F occurs hrec hmem a z hz q x).trans hh.symm

/-- A name satisfying the actual union occurrence law gives Union for the
entire quotient carrier. -/
theorem quotient_union (F : AtomicForcing P Name)
    (occurs : SetNameForcingLaws.Occurrence P Name)
    (hrec : SetNameForcingLaws.SatisfiesRecursion occurs F.eqv)
    (hmem : ∀ p a b, F.member p a b ↔ SetNameForcingLaws.Member occurs F.eqv p a b)
    (hunion : ∀ a : Name, ∃ z : Name,
      ∀ x p, occurs x p z ↔ UnionOccurrence occurs a x p)
    (G : Set P) (hG : OrderFilter G) (hAdeq : Adequate F G) :
    ∀ a : Carrier F G hG, ∃ z : Carrier F G hG,
      ∀ x : Carrier F G hG, relation F G hG x z ↔
        ∃ y : Carrier F G hG, relation F G hG y a ∧ relation F G hG x y := by
  intro a
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG a
  obtain ⟨z, hz⟩ := hunion a
  obtain ⟨p, hpG⟩ := hG.nonempty
  refine ⟨nameClass F G hG z, ?_⟩
  exact (realize_unionMembershipFormula _ _).mp
    (sound F G hG hAdeq unionMembershipFormula
      (extend a (extend z Fin.elim0)) hpG
      (forces_unionMembership F occurs hrec hmem a z hz p))

end Boffa.SetNameQuotientAxioms
