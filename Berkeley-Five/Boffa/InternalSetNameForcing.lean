import Boffa.InternalAtomicForcing
import Boffa.InternalSetNameForcingFormulas

namespace Boffa.InternalSetNameForcing

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalNameRelations InternalSetNameForcingFormulas

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The constructed equality solves the standard recursive clauses on the
full carrier of all ground-coded names. -/
theorem satisfiesRecursion (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ p q : GroundPoset.Condition S, Rel E r p.val q.val ↔ p ≤ q) :
    SetNameForcingLaws.SatisfiesRecursion
      (codeOccurrence S (Subtype.val : Name E S.carrier → M))
      (fun p a b => Eqv E S.carrier r p.val a.val b.val) := by
  intro p a b
  exact (eqv_iff_rawEquality hZF p.property a.property b.property).trans
    (rawEqualityOf_iff S r horder Subtype.val (fullName_children hZF S)
      (Eqv E S.carrier r) p a b)

/-- The same recursively characterized relation is available as an actual
ground graph on each closed family. -/
theorem bounded_satisfiesRecursion (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ p q : GroundPoset.Condition S, Rel E r p.val q.val ↔ p ≤ q)
    {D : M} (hD : ClosedNames E S.carrier D) :
    SetNameForcingLaws.SatisfiesRecursion
      (codeOccurrence S (Subtype.val : {x : M // E x D} → M))
      (fun p a b => TripleRel E (eqvGraph hZF S.carrier D r) p.val a.val b.val) := by
  intro p a b
  exact (triple_eqvGraph_iff hZF p.property a.property b.property).trans
    ((eqv_iff_rawEquality_of_closed hZF hD p.property a.property b.property).trans
      ((rawEqualityOf_congr_on hZF hD
        (fun p a b hp ha hb => (triple_eqvGraph_iff hZF hp ha hb).symm)
          a.property b.property).trans
        (rawEqualityOf_iff S r horder Subtype.val (boundedName_children hZF S hD)
          (TripleRel E (eqvGraph hZF S.carrier D r)) p a b)))

/-- The actual diagonal graph is a postfixed candidate; attached children
remain in the same closed family, so every needed diagonal tuple is present. -/
theorem diagonal_postfixed (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ p q : GroundPoset.Condition S, Rel E r p.val q.val ↔ p ≤ q)
    {D : M} (hD : ClosedNames E S.carrier D) :
    IsPostfixed E S.carrier D r (diagonal hZF S.carrier D) := by
  refine ⟨diagonal_typed hZF S.carrier D, ?_⟩
  intro p a b _ ha _ hab
  have heq := ((triple_diagonal hZF S.carrier D p a b).mp hab).2.2
  subst b
  have hsub : rawSubset E S.carrier r (diagonal hZF S.carrier D) p a a := by
    intro c s hs hcs q hq _ hqs t ht htq
    let t' : GroundPoset.Condition S := ⟨t, ht⟩
    let q' : GroundPoset.Condition S := ⟨q, hq⟩
    let s' : GroundPoset.Condition S := ⟨s, hs⟩
    have hts : Rel E r t s :=
      (horder t' s').mpr (((horder t' q').mp htq).trans ((horder q' s').mp hqs))
    have hc := (child_mem_closed hZF hD ha hcs).1
    exact ⟨t, ht, (horder t' t').mpr le_rfl, c, s, hs, hcs, hts,
      (triple_diagonal hZF S.carrier D t c c).mpr ⟨ht, hc, rfl⟩⟩
  exact ⟨hsub, hsub⟩

theorem eqv_refl (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ p q : GroundPoset.Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (p : GroundPoset.Condition S) (a : Name E S.carrier) :
    Eqv E S.carrier r p.val a.val a.val := by
  obtain ⟨D, haD, hD⟩ := a.property
  exact eqv_of_postfixed hZF hD (diagonal_postfixed hZF S r horder hD)
    ((triple_diagonal hZF S.carrier D p.val a.val a.val).mpr
      ⟨p.property, haD, rfl⟩)

/-- Composing the actual restricted equality graph with itself gives an
actual postfixed candidate. This proves transitivity without an external
induction principle on the possibly ill-founded name carrier. -/
theorem composition_postfixed (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ p q : GroundPoset.Condition S, Rel E r p.val q.val ↔ p ≤ q)
    {D : M} (hD : ClosedNames E S.carrier D) :
    IsPostfixed E S.carrier D r
      (InternalNameRelations.compose hZF (eqvGraph hZF S.carrier D r)
        (eqvGraph hZF S.carrier D r) S.carrier D D) := by
  let R := eqvGraph hZF S.carrier D r
  let C := InternalNameRelations.compose hZF R R S.carrier D D
  let N := {x : M // E x D}
  let Q : GroundPoset.Condition S → N → N → Prop :=
    fun p a b => TripleRel E R p.val a.val b.val
  have hR : IsTripleRelation E R S.carrier D D := eqvGraph_typed hZF _ _ _
  have hrec : SetNameForcingLaws.SatisfiesRecursion
      (codeOccurrence S (Subtype.val : N → M)) Q :=
    bounded_satisfiesRecursion hZF S r horder hD
  have hmap : ∀ p : GroundPoset.Condition S, ∀ a b : N,
      SetNameForcingLaws.Compose Q Q p a b → TripleRel E C p.val a.val b.val := by
    intro p a b h
    obtain ⟨c, hac, hcb⟩ := h
    exact (triple_compose_iff hZF hR hR p.val a.val b.val).mpr ⟨c.val, hac, hcb⟩
  refine ⟨compose_typed hZF R R S.carrier D D, ?_⟩
  intro p a b hp ha hb hab
  let p' : GroundPoset.Condition S := ⟨p, hp⟩
  let a' : N := ⟨a, ha⟩
  let b' : N := ⟨b, hb⟩
  obtain ⟨c, hac, hcb⟩ := (triple_compose_iff hZF hR hR p a b).mp hab
  have hc : E c D := (triple_typed hZF hR hac).2.2
  have hcomp : SetNameForcingLaws.Compose Q Q p' a' b' := ⟨⟨c, hc⟩, hac, hcb⟩
  have hcl := SetNameForcingLaws.compose_postfixed hrec p' a' b' hcomp
  have hcl' := SetNameForcingLaws.equality_mono_relation hmap hcl
  exact (rawEqualityOf_iff S r horder (Subtype.val : N → M)
    (boundedName_children hZF S hD) (TripleRel E C) p' a' b').mpr hcl'

theorem eqv_trans (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ p q : GroundPoset.Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (p : GroundPoset.Condition S) (a b c : Name E S.carrier)
    (hab : Eqv E S.carrier r p.val a.val b.val)
    (hbc : Eqv E S.carrier r p.val b.val c.val) :
    Eqv E S.carrier r p.val a.val c.val := by
  obtain ⟨D, hD, haD, hbD, hcD⟩ := exists_closed_triple hZF a.property b.property c.property
  have hab' := (triple_eqvGraph_iff hZF p.property haD hbD).mpr hab
  have hbc' := (triple_eqvGraph_iff hZF p.property hbD hcD).mpr hbc
  have hR := eqvGraph_typed hZF S.carrier D r
  exact eqv_of_postfixed hZF hD (composition_postfixed hZF S r horder hD)
    ((triple_compose_iff hZF hR hR p.val a.val c.val).mpr ⟨b.val, hab', hbc'⟩)

/-- All fields of the atomic forcing interface are derived for the full
ground name carrier. The only supplied structural data are ZF, the ground
poset, and an actual ground graph representing its order. -/
def atomic (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ p q : GroundPoset.Condition S, Rel E r p.val q.val ↔ p ≤ q) :
    ForcingSemantics.AtomicForcing (GroundPoset.Condition S) (Name E S.carrier) :=
  SetNameForcingLaws.atomicOfRecursion
    (codeOccurrence S (Subtype.val : Name E S.carrier → M))
    (fun p a b => Eqv E S.carrier r p.val a.val b.val)
    (satisfiesRecursion hZF S r horder)
    (eqv_refl hZF S r horder) (eqv_trans hZF S r horder)

theorem atomic_eqv_iff (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ p q : GroundPoset.Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (p : GroundPoset.Condition S) (a b : Name E S.carrier) :
    (atomic hZF S r horder).eqv p a b ↔ Eqv E S.carrier r p.val a.val b.val := Iff.rfl

theorem atomic_member_iff (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ p q : GroundPoset.Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (p : GroundPoset.Condition S) (a b : Name E S.carrier) :
    (atomic hZF S r horder).member p a b ↔ Member E S.carrier r p.val a.val b.val :=
  (rawMemberOf_iff S r horder Subtype.val (fullName_children hZF S)
    (Eqv E S.carrier r) p a b).symm

end Boffa.InternalSetNameForcing
