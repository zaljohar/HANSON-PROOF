import Boffa.InternalNameInterpretation
import Boffa.InternalOmega

/-!
# Infinity in the actual full set-name generic quotient

The checked ground omega has exactly the checked ground natural numbers
as members. Checked empty and checked successors have their full intended
membership equations against every quotient object. Hence checked omega
witnesses the complete Infinity field of ZFModel in the quotient.

The ground omega remains its original internal object and may be externally
nonstandard. No induction on external natural numbers or ground membership
is used. The actual generic and a largest ground condition are explicit.
-/

namespace Boffa.InternalSetNameInfinity

open MembershipLanguage InternalSets InternalOmega InternalSetNameForcing
  InternalCheckEmbedding InternalNameInterpretation GroundPoset GenericQuotient
  InternalFunctionFormulas

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The checked empty set has no members even among arbitrary quotient
objects, not merely among the embedded ground objects. -/
theorem checked_empty (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) :
    ∀ z : Carrier (atomic hZF S r horder) G hG.filter,
      ¬ relation (atomic hZF S r horder) G hG.filter z
        (groundMap hZF S r horder t G hG.filter (empty hZF)) := by
  intro z hz
  obtain ⟨x, hx, _⟩ :=
    (member_check_iff_ground hZF S r horder t htop G hG z (empty hZF)).mp hz
  exact mem_empty hZF x hx

/-- A checked successor is a genuine successor in the quotient, with its
membership equation valid for every quotient object. -/
theorem checked_successor (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) (x : M) :
    ∀ z : Carrier (atomic hZF S r horder) G hG.filter,
      relation (atomic hZF S r horder) G hG.filter z
        (groundMap hZF S r horder t G hG.filter (succ hZF x)) ↔
      relation (atomic hZF S r horder) G hG.filter z
        (groundMap hZF S r horder t G hG.filter x) ∨
        z = groundMap hZF S r horder t G hG.filter x := by
  intro z
  rw [member_check_iff_ground hZF S r horder t htop G hG z (succ hZF x),
    member_check_iff_ground hZF S r horder t htop G hG z x]
  constructor
  · rintro ⟨y, hy, hzy⟩
    rcases (mem_succ hZF y x).mp hy with hyx | hyx
    · exact Or.inl ⟨y, hyx, hzy⟩
    · subst y
      exact Or.inr hzy
  · rintro (⟨y, hyx, hzy⟩ | hzx)
    · exact ⟨y, (mem_succ hZF y x).mpr (Or.inl hyx), hzy⟩
    · exact ⟨x, (mem_succ hZF x x).mpr (Or.inr rfl), hzx⟩

/-- The members of checked omega are precisely the images of the ground
model's own natural numbers, including its nonstandard ones when present. -/
theorem checked_omega_members (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G)
    (z : Carrier (atomic hZF S r horder) G hG.filter) :
    relation (atomic hZF S r horder) G hG.filter z
      (groundMap hZF S r horder t G hG.filter (omega hZF)) ↔
      ∃ n : M, E n (omega hZF) ∧ z = groundMap hZF S r horder t G hG.filter n :=
  member_check_iff_ground hZF S r horder t htop G hG z (omega hZF)

/-- The full Infinity field, with no restriction of its universal
quantifiers to names of any predetermined ground rank or to ground images. -/
theorem quotient_infinity (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) :
    ∃ i e : Carrier (atomic hZF S r horder) G hG.filter,
      (∀ x, ¬ relation (atomic hZF S r horder) G hG.filter x e) ∧
      relation (atomic hZF S r horder) G hG.filter e i ∧
      ∀ x, relation (atomic hZF S r horder) G hG.filter x i →
        ∃ s, (∀ y, relation (atomic hZF S r horder) G hG.filter y s ↔
          relation (atomic hZF S r horder) G hG.filter y x ∨ y = x) ∧
          relation (atomic hZF S r horder) G hG.filter s i := by
  refine ⟨groundMap hZF S r horder t G hG.filter (omega hZF),
    groundMap hZF S r horder t G hG.filter (empty hZF),
    checked_empty hZF S r horder t htop G hG, ?_, ?_⟩
  · exact (groundMap_member_iff hZF S r horder t htop G hG.filter _ _).mpr
      (empty_mem_omega hZF)
  · intro x hx
    obtain ⟨n, hn, hxn⟩ := (checked_omega_members hZF S r horder t htop G hG x).mp hx
    subst x
    refine ⟨groundMap hZF S r horder t G hG.filter (succ hZF n),
      checked_successor hZF S r horder t htop G hG n, ?_⟩
    exact (groundMap_member_iff hZF S r horder t htop G hG.filter _ _).mpr
      (succ_mem_omega hZF hn)

end Boffa.InternalSetNameInfinity
