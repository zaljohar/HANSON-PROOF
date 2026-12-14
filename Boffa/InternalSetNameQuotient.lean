import Boffa.InternalSetNameRepresentation
import Boffa.SetNameQuotientAxioms

/-!
# Extensionality, Empty Set, Pairing, and Union for the full-name quotient

All names and their constructors are actual objects of the ground ZF model.
The atomic forcing relation is the constructed full set-name relation, and
adequacy follows from actual ground genericity through its representation.
No separate extensionality, pairing, atomic-law, or truth hypothesis is used.
These four axioms are not a claim that the whole quotient satisfies ZF.
-/

namespace Boffa.InternalSetNameQuotient

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalSetNameForcingFormulas GenericQuotient ForcingTruth

universe u
variable {M : Type u} {E : M → M → Prop}

theorem rel_product_iff (hZF : ZFModel E) (A B a b : M) :
    Rel E (product hZF A B) a b ↔ E a A ∧ E b B := by
  rw [rel_iff_mem_orderedPair hZF, mem_product hZF]
  constructor
  · rintro ⟨a', ha, b', hb, heq⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF a b a' b').mp heq
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- The two specified child names are attached to every ground condition. -/
noncomputable def pairName (hZF : ZFModel E) (P : M) (a b : Name E P) : Name E P :=
  ⟨product hZF (pair hZF a.val b.val) P, name_product hZF (by
    intro x hx
    rcases (mem_pair hZF x a.val b.val).mp hx with rfl | rfl
    · exact a.property
    · exact b.property)⟩

theorem pairName_occurrence (hZF : ZFModel E) (S : GroundPoset.Poset E)
    (a b c : Name E S.carrier) (s : GroundPoset.Condition S) :
    codeOccurrence S Subtype.val c s (pairName hZF S.carrier a b) ↔ c = a ∨ c = b := by
  change Rel E (product hZF (pair hZF a.val b.val) S.carrier) c.val s.val ↔ _
  rw [rel_product_iff hZF, mem_pair hZF]
  constructor
  · rintro ⟨hc, _⟩
    exact hc.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, s.property⟩
    · exact ⟨Or.inr rfl, s.property⟩

theorem emptyName_no_occurrence (hZF : ZFModel E) (S : GroundPoset.Poset E)
    (c : Name E S.carrier) (s : GroundPoset.Condition S) :
    ¬ codeOccurrence S Subtype.val c s (emptyName hZF S.carrier) := by
  rintro ⟨z, _, hz⟩
  exact mem_empty hZF z hz

/-- The concrete name-pair occurrence predicate used for a union name. -/
def UnionEntry (E : M → M → Prop) (P r a x p : M) : Prop :=
  ∃ y s t : M, E s P ∧ E t P ∧ Rel E a y s ∧ Rel E y x t ∧
    Rel E r p s ∧ Rel E r p t

/-- Slots `[x,p,a,P,r]`. -/
def unionEntryFormula : Formula 5 :=
  ((Formula.member 1 6).and ((Formula.member 0 6).and
    ((relAt 5 2 1).and ((relAt 2 3 0).and
      ((relAt 7 4 1).and (relAt 7 4 0)))))).exists_.exists_.exists_

@[simp] theorem realize_unionEntryFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E unionEntryFormula env ↔
      UnionEntry E (env 3) (env 4) (env 2) (env 0) (env 1) := by
  simp only [unionEntryFormula, realize_exists, realize_and, Realize,
    realize_relAt, UnionEntry]
  rfl

/-- Separation from a ground product constructs the entire union name. -/
noncomputable def unionName (hZF : ZFModel E) (P r : M) (a : Name E P) : Name E P :=
  ⟨InternalRelationOperations.graph hZF unionEntryFormula
      (extend a.val (extend P (extend r Fin.elim0))) (nameClosure hZF a.property) P,
    name_of_relation hZF (isNameClosure_nameClosure hZF a.property).2.1
      (InternalRelationOperations.graph_relation hZF _ _ _ _)⟩

theorem rel_unionName (hZF : ZFModel E) (P r : M) (a : Name E P) (x p : M) :
    Rel E (unionName hZF P r a).val x p ↔ E p P ∧ UnionEntry E P r a.val x p := by
  change Rel E (InternalRelationOperations.graph hZF unionEntryFormula
    (extend a.val (extend P (extend r Fin.elim0))) (nameClosure hZF a.property) P) x p ↔ _
  rw [InternalRelationOperations.rel_graph hZF, realize_unionEntryFormula]
  change (E x (nameClosure hZF a.property) ∧ E p P ∧ UnionEntry E P r a.val x p) ↔ _
  constructor
  · intro h
    exact h.2
  · rintro ⟨hp, hentry⟩
    have hex := hentry
    obtain ⟨y, s, t, _, _, hays, hyxt, _, _⟩ := hex
    have hC := isNameClosure_nameClosure hZF a.property
    have hy := (child_mem_closed hZF hC.2.1 hC.1 hays).1
    have hx := (child_mem_closed hZF hC.2.1 hy hyxt).1
    exact ⟨hx, hp, hentry⟩

theorem unionName_occurrence (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (a x : Name E S.carrier) (p : GroundPoset.Condition S) :
    codeOccurrence S Subtype.val x p (unionName hZF S.carrier r a) ↔
      SetNameQuotientAxioms.UnionOccurrence (codeOccurrence S Subtype.val) a x p := by
  change Rel E (unionName hZF S.carrier r a).val x.val p.val ↔ _
  rw [rel_unionName hZF]
  constructor
  · rintro ⟨_, y, s, t, hs, ht, hays, hyxt, hps, hpt⟩
    let y' : Name E S.carrier := ⟨y, (name_child hZF a.property hays).1⟩
    let s' : GroundPoset.Condition S := ⟨s, hs⟩
    let t' : GroundPoset.Condition S := ⟨t, ht⟩
    exact ⟨y', s', t', hays, hyxt, (horder p s').mp hps, (horder p t').mp hpt⟩
  · rintro ⟨y, s, t, hays, hyxt, hps, hpt⟩
    exact ⟨p.property, y.val, s.val, t.val, s.property, t.property,
      hays, hyxt, (horder p s).mpr hps, (horder p t).mpr hpt⟩

/-- Extensionality for the full actual ground-name quotient. -/
theorem extensionality (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (GroundPoset.Condition S)) (hG : GroundPoset.Generic S G) :
    ∀ a b : Carrier (InternalSetNameForcing.atomic hZF S r horder) G hG.filter,
      (∀ x, relation (InternalSetNameForcing.atomic hZF S r horder) G hG.filter x a ↔
        relation (InternalSetNameForcing.atomic hZF S r horder) G hG.filter x b) → a = b := by
  apply SetNameQuotientAxioms.quotient_extensionality
    (InternalSetNameForcing.atomic hZF S r horder)
    (codeOccurrence S Subtype.val)
    (InternalSetNameForcing.satisfiesRecursion hZF S r horder)
    (fun _ _ _ => Iff.rfl) G hG.filter
  exact GroundForcing.generic_adequate hZF
    (InternalSetNameRepresentation.representation hZF S r horder) hG

/-- The represented empty name gives an empty object even for any filter. -/
theorem empty_set (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (GroundPoset.Condition S)) (hG : OrderFilter G) :
    ∃ z : Carrier (InternalSetNameForcing.atomic hZF S r horder) G hG,
      ∀ x, ¬ relation (InternalSetNameForcing.atomic hZF S r horder) G hG x z :=
  SetNameQuotientAxioms.quotient_empty_set
    (InternalSetNameForcing.atomic hZF S r horder)
    (codeOccurrence S Subtype.val) (fun _ _ _ => Iff.rfl)
    (emptyName hZF S.carrier) (emptyName_no_occurrence hZF S) G hG

/-- Pairing is realized by an actual ground product name and holds for
all elements of the full generic quotient. -/
theorem pairing (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (GroundPoset.Condition S)) (hG : GroundPoset.Generic S G) :
    ∀ a b : Carrier (InternalSetNameForcing.atomic hZF S r horder) G hG.filter,
      ∃ z, ∀ x, relation (InternalSetNameForcing.atomic hZF S r horder) G hG.filter x z ↔
        x = a ∨ x = b := by
  apply SetNameQuotientAxioms.quotient_pairing
    (InternalSetNameForcing.atomic hZF S r horder)
    (codeOccurrence S Subtype.val) (fun _ _ _ => Iff.rfl)
  · intro a b
    exact ⟨pairName hZF S.carrier a b, pairName_occurrence hZF S a b⟩
  · exact GroundForcing.generic_adequate hZF
      (InternalSetNameRepresentation.representation hZF S r horder) hG

/-- Union for the full generic quotient, with the witness name constructed
by actual first-order Separation over a hereditary ground name family. -/
theorem union_axiom (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (GroundPoset.Condition S)) (hG : GroundPoset.Generic S G) :
    ∀ a : Carrier (InternalSetNameForcing.atomic hZF S r horder) G hG.filter,
      ∃ z, ∀ x, relation (InternalSetNameForcing.atomic hZF S r horder) G hG.filter x z ↔
        ∃ y, relation (InternalSetNameForcing.atomic hZF S r horder) G hG.filter y a ∧
          relation (InternalSetNameForcing.atomic hZF S r horder) G hG.filter x y := by
  apply SetNameQuotientAxioms.quotient_union
    (InternalSetNameForcing.atomic hZF S r horder)
    (codeOccurrence S Subtype.val)
    (InternalSetNameForcing.satisfiesRecursion hZF S r horder)
    (fun _ _ _ => Iff.rfl)
  · intro a
    exact ⟨unionName hZF S.carrier r a, unionName_occurrence hZF S r horder a⟩
  · exact GroundForcing.generic_adequate hZF
      (InternalSetNameRepresentation.representation hZF S r horder) hG

end Boffa.InternalSetNameQuotient
