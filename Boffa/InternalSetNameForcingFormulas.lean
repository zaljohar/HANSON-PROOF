import Boffa.InternalRawForcing
import Boffa.InternalNameRelations
import Boffa.InternalSetNames
import Boffa.SetNameForcingLaws
import Boffa.GroundPoset

namespace Boffa.InternalSetNameForcingFormulas

open MembershipLanguage InternalSets InternalFunctionFormulas InternalNameRelations

universe u v
variable {M : Type u} {E : M → M → Prop}

/-- The occurrence relation read from actual ground name codes. -/
def codeOccurrence (S : GroundPoset.Poset E) {N : Type v} (code : N → M) :
    SetNameForcingLaws.Occurrence (GroundPoset.Condition S) N :=
  fun a p b => Rel E (code b) (code a) p.val

/-- Raw clauses agree with the abstract algebra for every represented name
carrier closed under children. The closure premise is discharged below for
both the full name class and each actual closed name family. -/
theorem rawMemberOf_iff (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    {N : Type v} (code : N → M)
    (hchild : ∀ b : N, ∀ c : M, ∀ s : GroundPoset.Condition S,
      Rel E (code b) c s.val → ∃ a : N, code a = c)
    (Q : M → M → M → Prop) (p : GroundPoset.Condition S) (a b : N) :
    RawMemberOf E S.carrier r Q p.val (code a) (code b) ↔
      SetNameForcingLaws.Member (codeOccurrence S code)
        (fun q x y => Q q.val (code x) (code y)) p a b := by
  constructor
  · intro h q hqp
    obtain ⟨t, ht, htq, c, s, hs, hcs, hts, hac⟩ :=
      h q.val q.property ((horder q p).mpr hqp)
    let t' : GroundPoset.Condition S := ⟨t, ht⟩
    let s' : GroundPoset.Condition S := ⟨s, hs⟩
    obtain ⟨c', hc'⟩ := hchild b c s' hcs
    refine ⟨t', (horder t' q).mp htq, c', s', ?_, (horder t' s').mp hts, ?_⟩
    · change Rel E (code b) (code c') s
      exact hc' ▸ hcs
    · change Q t (code a) (code c')
      exact hc' ▸ hac
  · intro h q hq hqp
    let q' : GroundPoset.Condition S := ⟨q, hq⟩
    obtain ⟨t, htq, c, s, hcs, hts, hac⟩ := h q' ((horder q' p).mp hqp)
    exact ⟨t.val, t.property, (horder t q').mpr htq, code c, s.val, s.property,
      hcs, (horder t s).mpr hts, hac⟩

theorem rawSubsetOf_iff (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    {N : Type v} (code : N → M)
    (hchild : ∀ b : N, ∀ c : M, ∀ s : GroundPoset.Condition S,
      Rel E (code b) c s.val → ∃ a : N, code a = c)
    (Q : M → M → M → Prop) (p : GroundPoset.Condition S) (a b : N) :
    RawSubsetOf E S.carrier r Q p.val (code a) (code b) ↔
      SetNameForcingLaws.Subset (codeOccurrence S code)
        (fun q x y => Q q.val (code x) (code y)) p a b := by
  constructor
  · intro h c s hcs q hqp hqs
    exact (rawMemberOf_iff S r horder code hchild Q q c b).mp
      (h (code c) s.val s.property hcs q.val q.property
        ((horder q p).mpr hqp) ((horder q s).mpr hqs))
  · intro h c s hs hcs q hq hqp hqs
    let s' : GroundPoset.Condition S := ⟨s, hs⟩
    let q' : GroundPoset.Condition S := ⟨q, hq⟩
    obtain ⟨c', hc'⟩ := hchild a c s' hcs
    have hcs' : codeOccurrence S code c' s' a := by
      change Rel E (code a) (code c') s
      exact hc' ▸ hcs
    have hh := (rawMemberOf_iff S r horder code hchild Q q' c' b).mpr
      (h c' s' hcs' q' ((horder q' p).mp hqp) ((horder q' s').mp hqs))
    change RawMemberOf E S.carrier r Q q (code c') (code b) at hh
    exact hc' ▸ hh

theorem rawEqualityOf_iff (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    {N : Type v} (code : N → M)
    (hchild : ∀ b : N, ∀ c : M, ∀ s : GroundPoset.Condition S,
      Rel E (code b) c s.val → ∃ a : N, code a = c)
    (Q : M → M → M → Prop) (p : GroundPoset.Condition S) (a b : N) :
    RawEqualityOf E S.carrier r Q p.val (code a) (code b) ↔
      SetNameForcingLaws.Equality (codeOccurrence S code)
        (fun q x y => Q q.val (code x) (code y)) p a b :=
  and_congr (rawSubsetOf_iff S r horder code hchild Q p a b)
    (rawSubsetOf_iff S r horder code hchild Q p b a)

/-- Every child of a full ground name is again in the full name carrier. -/
theorem fullName_children (hZF : ZFModel E) (S : GroundPoset.Poset E)
    (b : InternalSetNames.Name E S.carrier) (c : M) (s : GroundPoset.Condition S)
    (hcs : Rel E b.val c s.val) :
    ∃ a : InternalSetNames.Name E S.carrier, a.val = c :=
  ⟨⟨c, (InternalSetNames.name_child hZF b.property hcs).1⟩, rfl⟩

/-- An actual closed family also supplies the required carrier closure. -/
theorem boundedName_children (hZF : ZFModel E) (S : GroundPoset.Poset E)
    {D : M} (hD : InternalSetNames.ClosedNames E S.carrier D)
    (b : {x : M // E x D}) (c : M) (s : GroundPoset.Condition S)
    (hcs : Rel E b.val c s.val) : ∃ a : {x : M // E x D}, a.val = c :=
  ⟨⟨c, (InternalSetNames.child_mem_closed hZF hD b.property hcs).1⟩, rfl⟩

end Boffa.InternalSetNameForcingFormulas
