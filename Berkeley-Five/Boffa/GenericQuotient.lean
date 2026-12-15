import Boffa.ForcingSemantics

/-!
# The actual quotient membership structure of a filter

Equality between names means that one condition in the filter forces their
atomic equality. Directedness combines witnesses and makes this an actual
equivalence relation. Atomic membership descends to its quotient by the
proved equality congruence. No well-foundedness of the resulting membership
relation is assumed, and no ZF-model assertion is added.
-/

namespace Boffa.GenericQuotient

open ForcingSemantics

universe u v
variable {P : Type u} {Name : Type v} [Preorder P]

/-- Filters are nonempty, directed toward stronger conditions, and closed
toward weaker conditions. The order convention is `q ≤ p`: q is stronger. -/
structure OrderFilter (G : Set P) : Prop where
  nonempty : G.Nonempty
  directed : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q
  upward : ∀ p ∈ G, ∀ q, p ≤ q → q ∈ G

theorem OrderFilter.common_three {G : Set P} (hG : OrderFilter G)
    {p q r : P} (hp : p ∈ G) (hq : q ∈ G) (hr : r ∈ G) :
    ∃ s ∈ G, s ≤ p ∧ s ≤ q ∧ s ≤ r := by
  obtain ⟨t, ht, htp, htq⟩ := hG.directed p hp q hq
  obtain ⟨s, hs, hst, hsr⟩ := hG.directed t ht r hr
  exact ⟨s, hs, hst.trans htp, hst.trans htq, hsr⟩

/-- Equality witnessed by a condition in the filter. -/
def EqG (F : AtomicForcing P Name) (G : Set P) (a b : Name) : Prop :=
  ∃ p ∈ G, F.eqv p a b

/-- Atomic membership witnessed by a condition in the filter. -/
def MemG (F : AtomicForcing P Name) (G : Set P) (a b : Name) : Prop :=
  ∃ p ∈ G, F.member p a b

theorem eqG_refl (F : AtomicForcing P Name) {G : Set P} (hG : OrderFilter G) (a : Name) :
    EqG F G a a := by
  obtain ⟨p, hp⟩ := hG.nonempty
  exact ⟨p, hp, F.eqv_refl p a⟩

theorem eqG_symm (F : AtomicForcing P Name) {G : Set P} {a b : Name}
    (h : EqG F G a b) : EqG F G b a := by
  obtain ⟨p, hp, hab⟩ := h
  exact ⟨p, hp, F.eqv_symm p a b hab⟩

theorem eqG_trans (F : AtomicForcing P Name) {G : Set P} (hG : OrderFilter G)
    {a b c : Name} (hab : EqG F G a b) (hbc : EqG F G b c) : EqG F G a c := by
  obtain ⟨p, hp, hpab⟩ := hab
  obtain ⟨q, hq, hqbc⟩ := hbc
  obtain ⟨r, hr, hrp, hrq⟩ := hG.directed p hp q hq
  exact ⟨r, hr, F.eqv_trans r a b c (F.eqv_mono hrp hpab) (F.eqv_mono hrq hqbc)⟩

theorem memG_of_eqG (F : AtomicForcing P Name) {G : Set P} (hG : OrderFilter G)
    {a b a' b' : Name} (ha : EqG F G a a') (hb : EqG F G b b')
    (hm : MemG F G a b) : MemG F G a' b' := by
  obtain ⟨p, hp, hpa⟩ := ha
  obtain ⟨q, hq, hqb⟩ := hb
  obtain ⟨r, hr, hrm⟩ := hm
  obtain ⟨s, hs, hsp, hsq, hsr⟩ := hG.common_three hp hq hr
  exact ⟨s, hs, (F.member_congr s a b a' b'
    (F.eqv_mono hsp hpa) (F.eqv_mono hsq hqb)).mp (F.member_mono hsr hrm)⟩

theorem memG_congr (F : AtomicForcing P Name) {G : Set P} (hG : OrderFilter G)
    {a b a' b' : Name} (ha : EqG F G a a') (hb : EqG F G b b') :
    MemG F G a b ↔ MemG F G a' b' :=
  ⟨memG_of_eqG F hG ha hb, memG_of_eqG F hG (eqG_symm F ha) (eqG_symm F hb)⟩

/-- The actual equivalence relation used for the generic quotient. -/
def nameSetoid (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G) : Setoid Name where
  r := EqG F G
  iseqv := ⟨eqG_refl F hG, eqG_symm F, eqG_trans F hG⟩

abbrev Carrier (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G) :=
  Quotient (nameSetoid F G hG)

def nameClass (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G)
    (a : Name) : Carrier F G hG := Quotient.mk _ a

theorem nameClass_surjective (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G) :
    Function.Surjective (nameClass F G hG) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  exact ⟨a, rfl⟩

theorem nameClass_eq_iff (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G)
    (a b : Name) : nameClass F G hG a = nameClass F G hG b ↔ EqG F G a b := by
  constructor
  · exact Quotient.exact
  · intro h
    exact @Quotient.sound Name (nameSetoid F G hG) a b h

/-- Actual membership on the quotient, well-defined by atomic congruence. -/
def relation (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G) :
    Carrier F G hG → Carrier F G hG → Prop :=
  Quotient.lift₂ (MemG F G) (fun _ _ _ _ ha hb => propext (memG_congr F hG ha hb))

theorem relation_nameClass (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G)
    (a b : Name) : relation F G hG (nameClass F G hG a) (nameClass F G hG b) ↔
      MemG F G a b := Iff.rfl

end Boffa.GenericQuotient
