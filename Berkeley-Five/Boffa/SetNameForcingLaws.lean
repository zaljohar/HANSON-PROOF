import Boffa.ForcingSemantics

/-!
# Algebra of the standard set-name atomic forcing clauses

A name occurrence records a child name and the condition attached to it.
Membership is density of an equal child, and equality is mutual forced
inclusion. These operators are the ordinary recursive clauses for set names.

Persistence, density stability, and symmetry follow directly from those
clauses. Reflexivity and transitivity are reduced to the corresponding laws
for child names. The reductions are local implications, not an assumption of
external well-foundedness. A separate ground-set construction must supply the equality relation.
The greatest fixedpoint construction can obtain reflexivity and transitivity
from the actual diagonal and relational-composition candidates; this module
also proves the algebraic postfixed properties needed by that construction.
-/

namespace Boffa.SetNameForcingLaws

universe u v
variable {P : Type u} {Name : Type v} [Preorder P]

/-- `Occurs c s a` means that the name a contains the pair `(c,s)`. -/
abbrev Occurrence (P : Type u) (Name : Type v) := Name → P → Name → Prop

/-- The dense-equal-child clause for forced membership. -/
def Member (occurs : Occurrence P Name) (Q : P → Name → Name → Prop)
    (p : P) (a b : Name) : Prop :=
  ∀ q : P, q ≤ p → ∃ r : P, r ≤ q ∧
    ∃ c : Name, ∃ s : P, occurs c s b ∧ r ≤ s ∧ Q r a c

/-- Every attached child of a is forced to belong to b below the attachment. -/
def Subset (occurs : Occurrence P Name) (Q : P → Name → Name → Prop)
    (p : P) (a b : Name) : Prop :=
  ∀ c : Name, ∀ s : P, occurs c s a → ∀ q : P, q ≤ p → q ≤ s →
    Member occurs Q q c b

/-- The ordinary equality recursion is mutual forced inclusion. -/
def Equality (occurs : Occurrence P Name) (Q : P → Name → Name → Prop)
    (p : P) (a b : Name) : Prop :=
  Subset occurs Q p a b ∧ Subset occurs Q p b a

/-- This is a recursive equation, not an existence claim for Q. Its inputs
remain explicit in every theorem below. -/
def SatisfiesRecursion (occurs : Occurrence P Name)
    (Q : P → Name → Name → Prop) : Prop :=
  ∀ p a b, Q p a b ↔ Equality occurs Q p a b

variable {occurs : Occurrence P Name} {Q : P → Name → Name → Prop}

/-- Membership persistence is built into the outer universal quantifier. -/
theorem member_mono {p q : P} (hqp : q ≤ p) {a b : Name}
    (h : Member occurs Q p a b) : Member occurs Q q a b := by
  intro r hrq
  exact h r (hrq.trans hqp)

/-- The density operator is already density-stable for an arbitrary Q. -/
theorem member_stable (p : P) (a b : Name)
    (h : ∀ q : P, q ≤ p → ∃ r : P, r ≤ q ∧ Member occurs Q r a b) :
    Member occurs Q p a b := by
  intro q hqp
  obtain ⟨r, hrq, hr⟩ := h q hqp
  obtain ⟨s, hsr, c, t, hct, hst, hs⟩ := hr r le_rfl
  exact ⟨s, hsr.trans hrq, c, t, hct, hst, hs⟩

theorem subset_mono {p q : P} (hqp : q ≤ p) {a b : Name}
    (h : Subset occurs Q p a b) : Subset occurs Q q a b := by
  intro c s hcs r hrq hrs
  exact h c s hcs r (hrq.trans hqp) hrs

theorem subset_stable (p : P) (a b : Name)
    (h : ∀ q : P, q ≤ p → ∃ r : P, r ≤ q ∧ Subset occurs Q r a b) :
    Subset occurs Q p a b := by
  intro c s hcs q hqp hqs
  apply member_stable q c b
  intro r hrq
  obtain ⟨t, htr, ht⟩ := h r (hrq.trans hqp)
  exact ⟨t, htr, ht c s hcs t le_rfl ((htr.trans hrq).trans hqs)⟩

theorem equality_mono {p q : P} (hqp : q ≤ p) {a b : Name}
    (h : Equality occurs Q p a b) : Equality occurs Q q a b :=
  ⟨subset_mono hqp h.1, subset_mono hqp h.2⟩

theorem equality_stable (p : P) (a b : Name)
    (h : ∀ q : P, q ≤ p → ∃ r : P, r ≤ q ∧ Equality occurs Q r a b) :
    Equality occurs Q p a b := by
  constructor
  · apply subset_stable p a b
    intro q hqp
    obtain ⟨r, hrq, hr⟩ := h q hqp
    exact ⟨r, hrq, hr.1⟩
  · apply subset_stable p b a
    intro q hqp
    obtain ⟨r, hrq, hr⟩ := h q hqp
    exact ⟨r, hrq, hr.2⟩

theorem equality_symm {p : P} {a b : Name}
    (h : Equality occurs Q p a b) : Equality occurs Q p b a := ⟨h.2, h.1⟩

/-- Every solution of the recursive equation is persistent. -/
theorem eqv_mono (hQ : SatisfiesRecursion occurs Q)
    {p q : P} (hqp : q ≤ p) {a b : Name} (h : Q p a b) : Q q a b :=
  (hQ q a b).mpr (equality_mono hqp ((hQ p a b).mp h))

/-- Every solution of the recursive equation is density-stable. -/
theorem eqv_stable (hQ : SatisfiesRecursion occurs Q) (p : P) (a b : Name)
    (h : ∀ q : P, q ≤ p → ∃ r : P, r ≤ q ∧ Q r a b) : Q p a b := by
  apply (hQ p a b).mpr
  apply equality_stable p a b
  intro q hqp
  obtain ⟨r, hrq, hr⟩ := h q hqp
  exact ⟨r, hrq, (hQ r a b).mp hr⟩

theorem eqv_symm (hQ : SatisfiesRecursion occurs Q) {p : P} {a b : Name}
    (h : Q p a b) : Q p b a :=
  (hQ p b a).mpr (equality_symm ((hQ p a b).mp h))

/-- A displayed equal attached child gives the dense membership clause. -/
theorem member_of_occurs (hQ : SatisfiesRecursion occurs Q)
    {p s : P} {a b c : Name} (hcs : occurs c s b) (hps : p ≤ s)
    (hac : Q p a c) : Member occurs Q p a b := by
  intro q hqp
  exact ⟨q, le_rfl, c, s, hcs, hqp.trans hps, eqv_mono hQ hqp hac⟩

/-- Local reflexivity step: only the children of a require reflexivity.
This does not assert that arbitrary external name dependencies are well-founded. -/
theorem eqv_refl_of_children (hQ : SatisfiesRecursion occurs Q) (p : P) (a : Name)
    (ih : ∀ c : Name, ∀ s : P, occurs c s a → ∀ q : P, Q q c c) : Q p a a := by
  apply (hQ p a a).mpr
  have h : Subset occurs Q p a a := by
    intro c s hcs q _ hqs
    exact member_of_occurs hQ hcs hqs (ih c s hcs q)
  exact ⟨h, h⟩

/-- Transfer one forced inclusion through a second one. The needed equality
transitivity only concerns children of all three displayed names. -/
theorem subset_trans_of_children (hQ : SatisfiesRecursion occurs Q)
    {p : P} {a b c : Name}
    (hab : Subset occurs Q p a b) (hbc : Subset occurs Q p b c)
    (ih : ∀ x y z : Name, ∀ sx sy sz : P,
      occurs x sx a → occurs y sy b → occurs z sz c →
      ∀ r : P, Q r x y → Q r y z → Q r x z) :
    Subset occurs Q p a c := by
  intro x sx hxa q hqp hqs
  intro r hrq
  obtain ⟨t, htr, y, sy, hyb, htsy, htxy⟩ := hab x sx hxa q hqp hqs r hrq
  have htyp : t ≤ p := (htr.trans hrq).trans hqp
  obtain ⟨v, hvt, z, sz, hzc, hvsz, htyz⟩ := hbc y sy hyb t htyp htsy t le_rfl
  exact ⟨v, hvt.trans htr, z, sz, hzc, hvsz,
    ih x y z sx sy sz hxa hyb hzc v (eqv_mono hQ hvt htxy) htyz⟩

/-- Local transitivity step: the induction requirement decreases all three
names to attached children. Symmetry supplies the reverse inclusion. -/
theorem eqv_trans_of_children (hQ : SatisfiesRecursion occurs Q)
    {p : P} {a b c : Name} (hab : Q p a b) (hbc : Q p b c)
    (ih : ∀ x y z : Name, ∀ sx sy sz : P,
      occurs x sx a → occurs y sy b → occurs z sz c →
      ∀ r : P, Q r x y → Q r y z → Q r x z) : Q p a c := by
  have hab' := (hQ p a b).mp hab
  have hbc' := (hQ p b c).mp hbc
  apply (hQ p a c).mpr
  refine ⟨subset_trans_of_children hQ hab'.1 hbc'.1 ih, ?_⟩
  apply subset_trans_of_children hQ hbc'.2 hab'.2
  intro z y x sz sy sx hzc hyb hxa r hzy hyx
  exact eqv_symm hQ (ih x y z sx sy sz hxa hyb hzc r
    (eqv_symm hQ hyx) (eqv_symm hQ hzy))

/-- Once equality transitivity has been proved, membership respects its left
argument by strengthening a dense witness and composing equalities. -/
theorem member_congr_left (hQ : SatisfiesRecursion occurs Q)
    (htrans : ∀ p a b c, Q p a b → Q p b c → Q p a c)
    {p : P} {a a' b : Name} (haa : Q p a a') :
    Member occurs Q p a b ↔ Member occurs Q p a' b := by
  have transfer : ∀ {x y : Name}, Q p x y →
      Member occurs Q p x b → Member occurs Q p y b := by
    intro x y hxy hx q hqp
    obtain ⟨r, hrq, z, s, hzs, hrs, hxz⟩ := hx q hqp
    exact ⟨r, hrq, z, s, hzs, hrs,
      htrans r y x z (eqv_mono hQ (hrq.trans hqp) (eqv_symm hQ hxy)) hxz⟩
  exact ⟨transfer haa, transfer (eqv_symm hQ haa)⟩

/-- Membership respects its right argument after equality transitivity. -/
theorem member_congr_right (hQ : SatisfiesRecursion occurs Q)
    (htrans : ∀ p a b c, Q p a b → Q p b c → Q p a c)
    {p : P} {a b b' : Name} (hbb : Q p b b') :
    Member occurs Q p a b ↔ Member occurs Q p a b' := by
  have transfer : ∀ {x y : Name}, Q p x y →
      Member occurs Q p a x → Member occurs Q p a y := by
    intro x y hxy hx q hqp
    obtain ⟨r, hrq, z, s, hzs, hrs, haz⟩ := hx q hqp
    have hrp : r ≤ p := hrq.trans hqp
    have hzmem := ((hQ p x y).mp hxy).1 z s hzs r hrp hrs
    obtain ⟨t, htr, w, v, hwv, htv, hzw⟩ := hzmem r le_rfl
    exact ⟨t, htr.trans hrq, w, v, hwv, htv,
      htrans t a z w (eqv_mono hQ htr haz) hzw⟩
  exact ⟨transfer hbb, transfer (eqv_symm hQ hbb)⟩

theorem member_congr (hQ : SatisfiesRecursion occurs Q)
    (htrans : ∀ p a b c, Q p a b → Q p b c → Q p a c)
    {p : P} {a b a' b' : Name} (haa : Q p a a') (hbb : Q p b b') :
    Member occurs Q p a b ↔ Member occurs Q p a' b' :=
  (member_congr_left hQ htrans haa).trans (member_congr_right hQ htrans hbb)

/-- A postfixed relation is a candidate bisimulation for the clause operator. -/
def Postfixed (occurs : Occurrence P Name) (R : P → Name → Name → Prop) : Prop :=
  ∀ p a b, R p a b → Equality occurs R p a b

/-- Monotonicity here concerns the recursive relation, not conditions. -/
theorem member_mono_relation {R S : P → Name → Name → Prop}
    (hRS : ∀ p a b, R p a b → S p a b) {p : P} {a b : Name}
    (h : Member occurs R p a b) : Member occurs S p a b := by
  intro q hqp
  obtain ⟨r, hrq, c, s, hcs, hrs, hac⟩ := h q hqp
  exact ⟨r, hrq, c, s, hcs, hrs, hRS r a c hac⟩

theorem subset_mono_relation {R S : P → Name → Name → Prop}
    (hRS : ∀ p a b, R p a b → S p a b) {p : P} {a b : Name}
    (h : Subset occurs R p a b) : Subset occurs S p a b := by
  intro c s hcs q hqp hqs
  exact member_mono_relation hRS (h c s hcs q hqp hqs)

theorem equality_mono_relation {R S : P → Name → Name → Prop}
    (hRS : ∀ p a b, R p a b → S p a b) {p : P} {a b : Name}
    (h : Equality occurs R p a b) : Equality occurs S p a b :=
  ⟨subset_mono_relation hRS h.1, subset_mono_relation hRS h.2⟩

theorem recursion_postfixed (hQ : SatisfiesRecursion occurs Q) : Postfixed occurs Q :=
  fun p a b h => (hQ p a b).mp h

/-- The ordinary diagonal is a candidate independently of Foundation. -/
theorem diagonal_postfixed (occurs : Occurrence P Name) :
    Postfixed occurs (fun _ a b => a = b) := by
  intro p a b hab
  subst b
  have h : Subset occurs (fun _ a b => a = b) p a a := by
    intro c s hcs q _ hqs r hrq
    exact ⟨r, le_rfl, c, s, hcs, hrq.trans hqs, rfl⟩
  exact ⟨h, h⟩

/-- Pointwise relational composition keeps one intermediate name at the
same condition. For bounded ground names it is constructed by Separation. -/
def Compose (R S : P → Name → Name → Prop) (p : P) (a c : Name) : Prop :=
  ∃ b : Name, R p a b ∧ S p b c

/-- Composing a recursive solution with itself gives another postfixed
candidate. Dense refinements supply one intermediate child at the stronger
condition; no induction over names is used. -/
theorem compose_postfixed (hQ : SatisfiesRecursion occurs Q) :
    Postfixed occurs (Compose Q Q) := by
  intro p a c hac
  obtain ⟨b, hab, hbc⟩ := hac
  have hab' := (hQ p a b).mp hab
  have hbc' := (hQ p b c).mp hbc
  constructor
  · intro x sx hxa q hqp hqs r hrq
    obtain ⟨t, htr, y, sy, hyb, htsy, hxy⟩ := hab'.1 x sx hxa q hqp hqs r hrq
    have htp : t ≤ p := (htr.trans hrq).trans hqp
    obtain ⟨v, hvt, z, sz, hzc, hvsz, hyz⟩ := hbc'.1 y sy hyb t htp htsy t le_rfl
    exact ⟨v, hvt.trans htr, z, sz, hzc, hvsz, y, eqv_mono hQ hvt hxy, hyz⟩
  · intro z sz hzc q hqp hqs r hrq
    obtain ⟨t, htr, y, sy, hyb, htsy, hzy⟩ := hbc'.2 z sz hzc q hqp hqs r hrq
    have htp : t ≤ p := (htr.trans hrq).trans hqp
    obtain ⟨v, hvt, x, sx, hxa, hvsx, hyx⟩ := hab'.2 y sy hyb t htp htsy t le_rfl
    exact ⟨v, hvt.trans htr, x, sx, hxa, hvsx, y, eqv_mono hQ hvt hzy, hyx⟩

/-- Applying the monotone clause operator to a postfixed relation produces
another postfixed relation. This is the reverse-inclusion step in constructing
an actual greatest fixedpoint from the union of ground-coded candidates. -/
theorem equality_postfixed {R : P → Name → Name → Prop}
    (hR : Postfixed occurs R) : Postfixed occurs (Equality occurs R) := by
  intro p a b h
  exact equality_mono_relation hR h

/-- A union of candidate relations is postfixed. The theorem is algebraic;
the internal application must separately construct the indicated union set. -/
theorem union_postfixed {ι : Sort*} (R : ι → P → Name → Name → Prop)
    (hR : ∀ i, Postfixed occurs (R i)) :
    Postfixed occurs (fun p a b => ∃ i, R i p a b) := by
  intro p a b h
  obtain ⟨i, hi⟩ := h
  exact equality_mono_relation (fun p a b h => ⟨i, h⟩) (hR i p a b hi)

/-- No equality or membership axiom is hidden in the package: the recursive
solution plus the two explicitly remaining induction results are the inputs.
This constructor is conditional and is not the construction of that solution. -/
def atomicOfRecursion (occurs : Occurrence P Name) (Q : P → Name → Name → Prop)
    (hQ : SatisfiesRecursion occurs Q)
    (hrefl : ∀ p a, Q p a a)
    (htrans : ∀ p a b c, Q p a b → Q p b c → Q p a c) :
    ForcingSemantics.AtomicForcing P Name where
  eqv := Q
  member := Member occurs Q
  eqv_mono := fun h heq => eqv_mono hQ h heq
  member_mono := fun h hmem => member_mono h hmem
  eqv_stable := eqv_stable hQ
  member_stable := member_stable
  eqv_refl := hrefl
  eqv_symm := fun _ _ _ h => eqv_symm hQ h
  eqv_trans := htrans
  member_congr := fun _ _ _ _ _ ha hb => member_congr hQ htrans ha hb

end Boffa.SetNameForcingLaws
