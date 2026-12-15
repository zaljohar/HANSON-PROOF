import Boffa.InternalNameInterpretation
import Boffa.InternalSetNameQuotient

/-!
# The full Power Set axiom in the ground set-name quotient

For a fixed name a, its actual hereditary name family D supplies a ground
bound D times P for nice names of every quotient subset of a. Separation
constructs each nice representative using the definable atomic membership
relation. The actual ground power set of that bound therefore contains a
representative of every quotient subset.

A second actual separated name attaches each such representative precisely
at conditions forcing inclusion in a. Generic interpretation and the proved
truth theorem establish the complete quotient Power Set axiom. No output
bound, name-existence callback, or internal Choice is assumed.
-/

namespace Boffa.InternalSetNamePowerSet

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalSetNames InternalSetNameForcing
  GroundPoset ForcingSemantics GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A bounded nice representative records every condition that forces a
member of the closed name family to belong to u. -/
noncomputable def niceName (hZF : ZFModel E) (P r D : M)
    (hD : ClosedNames E P D) (u : Name E P) : Name E P :=
  ⟨graph hZF (InternalSetNameForcing.memberAt 1 0 4 2 3)
      (extend P (extend r (extend u.val Fin.elim0))) D P,
    name_of_relation hZF hD (graph_relation hZF _ _ _ _)⟩

theorem rel_niceName (hZF : ZFModel E) (S : Poset E) (r D : M)
    (horder : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (hD : ClosedNames E S.carrier D) (u c : Name E S.carrier) (p : Condition S) :
    Rel E (niceName hZF S.carrier r D hD u).val c.val p.val ↔
      E c.val D ∧ (atomic hZF S r horder).member p c u := by
  change Rel E (graph hZF (InternalSetNameForcing.memberAt 1 0 4 2 3)
    (extend S.carrier (extend r (extend u.val Fin.elim0))) D S.carrier) c.val p.val ↔ _
  rw [rel_graph hZF, InternalSetNameForcing.realize_memberAt]
  change (E c.val D ∧ E p.val S.carrier ∧
    InternalSetNameForcing.Member E S.carrier r p.val c.val u.val) ↔ _
  exact ⟨fun h => ⟨h.1, (atomic_member_iff hZF S r horder p c u).mpr h.2.2⟩,
    fun h => ⟨h.1, p.property, (atomic_member_iff hZF S r horder p c u).mp h.2⟩⟩

theorem niceName_subset_product (hZF : ZFModel E) (P r D : M)
    (hD : ClosedNames E P D) (u : Name E P) :
    Subset E (niceName hZF P r D hD u).val (product hZF D P) :=
  (relation_iff_subset_product hZF _ D P).mp (graph_relation hZF _ _ _ _)

/-- Every quotient subset of a has a nice representative inside the
actual power set of D times P. The representation equation is proved for
all quotient elements, using the full quotient's extensionality. -/
theorem niceName_class_eq (hZF : ZFModel E) (S : Poset E) (r D : M)
    (horder : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (hD : ClosedNames E S.carrier D) (a u : Name E S.carrier) (haD : E a.val D)
    (G : Set (Condition S)) (hG : Generic S G)
    (hu : ∀ x : Carrier (atomic hZF S r horder) G hG.filter,
      relation (atomic hZF S r horder) G hG.filter x
        (nameClass (atomic hZF S r horder) G hG.filter u) →
      relation (atomic hZF S r horder) G hG.filter x
        (nameClass (atomic hZF S r horder) G hG.filter a)) :
    nameClass (atomic hZF S r horder) G hG.filter (niceName hZF S.carrier r D hD u) =
      nameClass (atomic hZF S r horder) G hG.filter u := by
  let F := atomic hZF S r horder
  let b := niceName hZF S.carrier r D hD u
  apply InternalSetNameQuotient.extensionality hZF S r horder G hG
  intro x
  obtain ⟨x, rfl⟩ := nameClass_surjective F G hG.filter x
  constructor
  · intro hxb
    obtain ⟨c, p, hcp, hpG, hxc⟩ :=
      (InternalNameInterpretation.generic_occurrence hZF S r horder G hG x b).mp hxb
    have hcm := ((rel_niceName hZF S r D horder hD u c p).mp hcp).2
    have hcu : relation F G hG.filter (nameClass F G hG.filter c)
        (nameClass F G hG.filter u) :=
      (relation_nameClass F G hG.filter c u).mpr ⟨p, hpG, hcm⟩
    exact hxc ▸ hcu
  · intro hxu
    obtain ⟨c, s, hcs, _, hxc⟩ :=
      (InternalNameInterpretation.generic_occurrence hZF S r horder G hG x a).mp
        (hu _ hxu)
    have hcD := (child_mem_closed hZF hD haD hcs).1
    have hcu : relation F G hG.filter (nameClass F G hG.filter c)
        (nameClass F G hG.filter u) := hxc ▸ hxu
    obtain ⟨p, hpG, hpcm⟩ := (relation_nameClass F G hG.filter c u).mp hcu
    apply (InternalNameInterpretation.generic_occurrence hZF S r horder G hG x b).mpr
    exact ⟨c, p, (rel_niceName hZF S r D horder hD u c p).mpr ⟨hcD, hpcm⟩,
      hpG, hxc⟩

/-- Slots `[b,a]`: b is a subset of a in the interpreted membership. -/
def subsetFormula : Formula 2 :=
  .all ((Formula.member 0 1).implies (Formula.member 0 2))

@[simp] theorem realize_subsetFormula {X : Type*} (R : X → X → Prop) (env : Fin 2 → X) :
    Realize R subsetFormula env ↔ ∀ x : X, R x (env 0) → R x (env 1) := by
  rfl

/-- Translate scope `[p,P,r,b,a]` to graph-entry scope `[b,p,a,P,r]`. -/
def powerEntryVariables : Fin 5 → Fin 5 :=
  Fin.cases 1 (Fin.cases 3 (Fin.cases 4 (Fin.cases 0 (fun _ => 2))))

def powerEntryFormula : Formula 5 :=
  (InternalSetNameRepresentation.language.translate subsetFormula).rename powerEntryVariables

theorem powerEntry_valuation (b p a P r : M) :
    (fun i => extend b (extend p (extend a (extend P (extend r Fin.elim0))))
      (powerEntryVariables i)) =
      ForcingTranslation.valuation (InternalSetNameRepresentation.parameters P r) p (params2 b a) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) j
        · rfl
        · refine Fin.cases ?_ (fun j => Fin.elim0 j) j
          rfl

theorem realize_powerEntryFormula (E : M → M → Prop) (b p a P r : M) :
    Realize E powerEntryFormula
      (extend b (extend p (extend a (extend P (extend r Fin.elim0))))) ↔
      Realize E (InternalSetNameRepresentation.language.translate subsetFormula)
        (ForcingTranslation.valuation (InternalSetNameRepresentation.parameters P r) p
          (params2 b a)) := by
  rw [powerEntryFormula, realize_rename, powerEntry_valuation]

/-- Every ground subset of the indicated product is a valid full set name. -/
theorem name_of_mem_power_product (hZF : ZFModel E) {P D b : M}
    (hD : ClosedNames E P D) (hb : E b (power hZF (product hZF D P))) : IsName E P b :=
  name_of_subset_product hZF (fun _ hc => name_of_mem_closed hD hc)
    ((mem_power hZF b _).mp hb)

/-- The power name is an actual separated graph over the ground power set
of a bounded product of name codes and conditions. -/
noncomputable def powerName (hZF : ZFModel E) (S : Poset E) (r : M)
    (a : Name E S.carrier) : Name E S.carrier :=
  ⟨graph hZF powerEntryFormula (extend a.val (extend S.carrier (extend r Fin.elim0)))
      (power hZF (product hZF (nameClosure hZF a.property) S.carrier)) S.carrier,
    name_of_relation_to_names hZF
      (fun _ hb => name_of_mem_power_product hZF
        (isNameClosure_nameClosure hZF a.property).2.1 hb)
      (graph_relation hZF _ _ _ _)⟩

theorem rel_powerName (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (a b : Name E S.carrier) (p : Condition S) :
    Rel E (powerName hZF S r a).val b.val p.val ↔
      E b.val (power hZF (product hZF (nameClosure hZF a.property) S.carrier)) ∧
        Forces (atomic hZF S r horder) p subsetFormula (params2 b a) := by
  change Rel E (graph hZF powerEntryFormula
    (extend a.val (extend S.carrier (extend r Fin.elim0)))
    (power hZF (product hZF (nameClosure hZF a.property) S.carrier)) S.carrier)
      b.val p.val ↔ _
  rw [rel_graph hZF, realize_powerEntryFormula]
  have hforce := InternalSetNameRepresentation.realize_forcing hZF S r horder
    p subsetFormula (params2 b a)
  have hval : (fun i : Fin 2 => (params2 b a i).val) = params2 b.val a.val := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun j => Fin.elim0 j) j
      rfl
  rw [hval] at hforce
  exact ⟨fun h => ⟨h.1, hforce.mp h.2.2⟩,
    fun h => ⟨h.1, p.property, hforce.mpr h.2⟩⟩

/-- Specialization of the already proved full truth theorem to inclusion. -/
theorem subset_truth (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (G : Set (Condition S)) (hG : Generic S G) (b a : Name E S.carrier) :
    (∀ x : Carrier (atomic hZF S r horder) G hG.filter,
      relation (atomic hZF S r horder) G hG.filter x
        (nameClass (atomic hZF S r horder) G hG.filter b) →
      relation (atomic hZF S r horder) G hG.filter x
        (nameClass (atomic hZF S r horder) G hG.filter a)) ↔
      ∃ p ∈ G, Forces (atomic hZF S r horder) p subsetFormula (params2 b a) := by
  exact (realize_subsetFormula
    (relation (atomic hZF S r horder) G hG.filter)
    (fun i => nameClass (atomic hZF S r horder) G hG.filter (params2 b a i))).symm.trans
      (InternalSetNameRepresentation.truth hZF S r horder G hG subsetFormula (params2 b a))

/-- Exact interpretation of the constructed power name. Every quotient
subset is covered, because it has a bounded nice representative. -/
theorem powerName_member_iff (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (G : Set (Condition S)) (hG : Generic S G) (a b : Name E S.carrier) :
    relation (atomic hZF S r horder) G hG.filter
      (nameClass (atomic hZF S r horder) G hG.filter b)
      (nameClass (atomic hZF S r horder) G hG.filter (powerName hZF S r a)) ↔
      ∀ x : Carrier (atomic hZF S r horder) G hG.filter,
        relation (atomic hZF S r horder) G hG.filter x
          (nameClass (atomic hZF S r horder) G hG.filter b) →
        relation (atomic hZF S r horder) G hG.filter x
          (nameClass (atomic hZF S r horder) G hG.filter a) := by
  let F := atomic hZF S r horder
  constructor
  · intro hb
    obtain ⟨c, p, hcp, hpG, hbc⟩ :=
      (InternalNameInterpretation.generic_occurrence hZF S r horder G hG
        b (powerName hZF S r a)).mp hb
    have hforced := ((rel_powerName hZF S r horder a c p).mp hcp).2
    have hsub := (subset_truth hZF S r horder G hG c a).mpr ⟨p, hpG, hforced⟩
    intro x hx
    exact hsub x (hbc ▸ hx)
  · intro hsub
    let D := nameClosure hZF a.property
    have hD := isNameClosure_nameClosure hZF a.property
    let c := niceName hZF S.carrier r D hD.2.1 b
    have hcb : nameClass F G hG.filter c = nameClass F G hG.filter b :=
      niceName_class_eq hZF S r D horder hD.2.1 a b hD.1 G hG hsub
    have hc : E c.val (power hZF (product hZF D S.carrier)) :=
      (mem_power hZF c.val _).mpr (niceName_subset_product hZF S.carrier r D hD.2.1 b)
    have hcsub : ∀ x : Carrier F G hG.filter,
        relation F G hG.filter x (nameClass F G hG.filter c) →
          relation F G hG.filter x (nameClass F G hG.filter a) := by
      intro x hx
      exact hsub x (hcb ▸ hx)
    obtain ⟨p, hpG, hp⟩ := (subset_truth hZF S r horder G hG c a).mp hcsub
    apply (InternalNameInterpretation.generic_occurrence hZF S r horder G hG
      b (powerName hZF S r a)).mpr
    exact ⟨c, p, (rel_powerName hZF S r horder a c p).mpr ⟨hc, hp⟩, hpG, hcb.symm⟩

/-- The full Power Set axiom on the entire quotient carrier. The subset
quantifier ranges over all quotient objects and all their members. -/
theorem power_set (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (G : Set (Condition S)) (hG : Generic S G) :
    ∀ a : Carrier (atomic hZF S r horder) G hG.filter,
      ∃ z : Carrier (atomic hZF S r horder) G hG.filter,
        IsPowerset (relation (atomic hZF S r horder) G hG.filter) a z := by
  intro a
  obtain ⟨a, rfl⟩ := nameClass_surjective (atomic hZF S r horder) G hG.filter a
  refine ⟨nameClass (atomic hZF S r horder) G hG.filter (powerName hZF S r a), ?_⟩
  intro b
  obtain ⟨b, rfl⟩ := nameClass_surjective (atomic hZF S r horder) G hG.filter b
  exact powerName_member_iff hZF S r horder G hG a b

end Boffa.InternalSetNamePowerSet
