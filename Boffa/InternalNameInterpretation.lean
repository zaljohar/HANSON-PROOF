import Boffa.InternalSetNameRepresentation
import Boffa.InternalCheckEmbedding

/-!
# Generic membership is witnessed by actual name occurrences

The quotient membership relation is connected to the actual pairs of its
ground names. A fixed first-order dense test is separated in the ground
model and met by genericity. This yields the usual interpretation equation
and shows that a checked ground set has exactly its checked ground members.
No full ZF theorem for the quotient is presumed.
-/

namespace Boffa.InternalNameInterpretation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalSetNameForcing GroundPoset ForcingSemantics GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

def Witness (E : M → M → Prop) (P r p a b : M) : Prop :=
  ∃ c s : M, E s P ∧ Rel E b c s ∧ Rel E r p s ∧ Eqv E P r p a c

def Negative (E : M → M → Prop) (P r p a b : M) : Prop :=
  ∀ q : M, E q P → Rel E r q p → ¬ InternalSetNameForcing.Member E P r q a b

def witnessFormula : Formula 5 :=
  ((Formula.member 0 5).and ((relAt 4 1 0).and
    ((relAt 6 2 0).and (eqvAt 2 3 1 5 6)))).exists_.exists_

@[simp] theorem realize_witnessFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E witnessFormula env ↔ Witness E (env 3) (env 4) (env 0) (env 1) (env 2) := by
  simp only [witnessFormula, realize_exists, realize_and, Realize, realize_relAt,
    realize_eqvAt, Witness]
  rfl

def negativeFormula : Formula 5 :=
  .all ((Formula.member 0 4).implies
    ((relAt 5 0 1).implies (InternalSetNameForcing.memberAt 0 2 3 4 5).neg))

@[simp] theorem realize_negativeFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E negativeFormula env ↔ Negative E (env 3) (env 4) (env 0) (env 1) (env 2) := by
  simp only [negativeFormula, Realize, realize_relAt, realize_neg,
    InternalSetNameForcing.realize_memberAt, Negative]
  rfl

def interpretationTestFormula : Formula 5 := negativeFormula.or witnessFormula

@[simp] theorem realize_interpretationTestFormula (E : M → M → Prop)
    (env : Fin 5 → M) :
    Realize E interpretationTestFormula env ↔
      Negative E (env 3) (env 4) (env 0) (env 1) (env 2) ∨
      Witness E (env 3) (env 4) (env 0) (env 1) (env 2) := by
  simp only [interpretationTestFormula, realize_or, realize_negativeFormula,
    realize_witnessFormula]

theorem negative_iff (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (p : Condition S) (a b : Name E S.carrier) :
    Negative E S.carrier r p.val a.val b.val ↔
      Forces (atomic hZF S r horder) p (Formula.member 0 1).neg (params2 a b) := by
  constructor
  · intro h q hqp hq
    exact h q.val q.property ((horder q p).mpr hqp)
      ((atomic_member_iff hZF S r horder q a b).mp hq)
  · intro h q hq hqp hm
    let q' : Condition S := ⟨q, hq⟩
    exact h q' ((horder q' p).mp hqp)
      ((atomic_member_iff hZF S r horder q' a b).mpr hm)

theorem interpretationTest_dense (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (a b : Name E S.carrier) :
    Dense (fun p : Condition S => Negative E S.carrier r p.val a.val b.val ∨
      Witness E S.carrier r p.val a.val b.val) := by
  intro p
  obtain ⟨q, hqp, hq⟩ := decision_dense (atomic hZF S r horder)
    (Formula.member 0 1) (params2 a b) p
  rcases hq with hm | hn
  · have hm' := (atomic_member_iff hZF S r horder q a b).mp hm
    obtain ⟨t, ht, htq, c, s, hs, hcs, hts, hac⟩ :=
      hm' q.val q.property ((horder q q).mpr le_rfl)
    let t' : Condition S := ⟨t, ht⟩
    exact ⟨t', ((horder t' q).mp htq).trans hqp, Or.inr ⟨c, s, hs, hcs, hts, hac⟩⟩
  · exact ⟨q, hqp, Or.inl ((negative_iff hZF S r horder q a b).mpr hn)⟩

theorem generic_occurrence (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G) (a b : Name E S.carrier) :
    relation (atomic hZF S r horder) G hG.filter
      (nameClass (atomic hZF S r horder) G hG.filter a)
      (nameClass (atomic hZF S r horder) G hG.filter b) ↔
      ∃ c : Name E S.carrier, ∃ s : Condition S, Rel E b.val c.val s.val ∧ s ∈ G ∧
        nameClass (atomic hZF S r horder) G hG.filter a =
          nameClass (atomic hZF S r horder) G hG.filter c := by
  let F := atomic hZF S r horder
  constructor
  · intro hab
    obtain ⟨p, hpG, hpm⟩ := (relation_nameClass F G hG.filter a b).mp hab
    let params : Fin 4 → M := extend a.val
      (extend b.val (extend S.carrier (extend r Fin.elim0)))
    obtain ⟨q, hqG, hq⟩ := hG.meets_definable hZF interpretationTestFormula params
      (fun q : Condition S => Negative E S.carrier r q.val a.val b.val ∨
        Witness E S.carrier r q.val a.val b.val)
      (fun q => (realize_interpretationTestFormula E (extend q.val params)).symm)
      (interpretationTest_dense hZF S r horder a b)
    rcases hq with hn | ⟨c, s, hs, hcs, hqs, hac⟩
    · obtain ⟨t, _, htp, htq⟩ := hG.filter.directed p hpG q hqG
      have htm := F.member_mono htp hpm
      exact False.elim ((negative_iff hZF S r horder q a b).mp hn t htq htm)
    · let c' : Name E S.carrier := ⟨c, (name_child hZF b.property hcs).1⟩
      let s' : Condition S := ⟨s, hs⟩
      refine ⟨c', s', hcs, hG.filter.upward q hqG s' ((horder q s').mp hqs), ?_⟩
      exact (nameClass_eq_iff F G hG.filter a c').mpr ⟨q, hqG, hac⟩
  · rintro ⟨c, s, hcs, hsG, hac⟩
    obtain ⟨p, hpG, hpeq⟩ := (nameClass_eq_iff F G hG.filter a c).mp hac
    obtain ⟨q, hqG, hqp, hqs⟩ := hG.filter.directed p hpG s hsG
    apply (relation_nameClass F G hG.filter a b).mpr
    refine ⟨q, hqG, ?_⟩
    exact SetNameForcingLaws.member_of_occurs (satisfiesRecursion hZF S r horder)
      hcs hqs (F.eqv_mono hqp hpeq)

/-- An arbitrary quotient object belongs to a checked ground set exactly
when it is the image of one of that set's ground members. -/
theorem member_check_iff_ground (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G)
    (z : Carrier (atomic hZF S r horder) G hG.filter) (X : M) :
    relation (atomic hZF S r horder) G hG.filter z
      (InternalCheckEmbedding.groundMap hZF S r horder t G hG.filter X) ↔
      ∃ x : M, E x X ∧ z =
        InternalCheckEmbedding.groundMap hZF S r horder t G hG.filter x := by
  let F := atomic hZF S r horder
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG.filter z
  change relation (atomic hZF S r horder) G hG.filter
    (nameClass (atomic hZF S r horder) G hG.filter a)
    (nameClass (atomic hZF S r horder) G hG.filter
      (InternalCheckNames.name hZF t.property X)) ↔ _
  rw [generic_occurrence hZF S r horder G hG a (InternalCheckNames.name hZF t.property X)]
  constructor
  · rintro ⟨c, s, hcs, _, hac⟩
    obtain ⟨_, x, hx, hcx⟩ := (InternalCheckNames.rel_check hZF t.val X c.val s.val).mp hcs
    refine ⟨x, hx, ?_⟩
    have hc : c = InternalCheckNames.name hZF t.property x := Subtype.ext hcx.symm
    exact hac.trans (congrArg (nameClass F G hG.filter) hc)
  · rintro ⟨x, hx, hax⟩
    obtain ⟨p, hpG⟩ := hG.filter.nonempty
    refine ⟨InternalCheckNames.name hZF t.property x, t,
      (InternalCheckNames.check_membership_iff hZF t.val X x).mpr hx,
      hG.filter.upward p hpG t (htop p), hax⟩

end Boffa.InternalNameInterpretation
