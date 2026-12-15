import Boffa.InternalSetNameForcing
import Boffa.InternalForcing
import Boffa.GroundForcing

/-!
# Full set-name representation and ground-generic truth

Every domain and atomic clause is given by an actual standard formula.
The equality and membership laws are constructed in InternalSetNameForcing.
An actual order graph is constructed for the internal reverse-inclusion
forcing. Thus its full set-name truth theorem needs no atomic presentation
or definability callback from the caller.
-/

namespace Boffa.InternalSetNameRepresentation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalSetNames ForcingSemantics ForcingTranslation
  GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The two fixed ground parameters are the condition carrier and its order graph. -/
def parameters (P r : M) : Fin 2 → M := params2 P r

def language : ForcingTranslation.Language 2 where
  isCondition := .member 0 1
  isName := InternalSetNames.nameAt 1 0
  below := relAt 3 0 1
  eqv := InternalSetNameForcing.eqvFormula
  member := InternalSetNameForcing.memberFormula

theorem representation (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p) :
    Representation language E (parameters S.carrier r)
      (InternalSetNameForcing.atomic hZF S r horder) Subtype.val Subtype.val where
  condition_iff := by
    intro x
    change E x S.carrier ↔ ∃ p : GroundPoset.Condition S, p.val = x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨p, h⟩ => h ▸ p.property⟩
  name_iff := by
    intro x
    change Realize E (InternalSetNames.nameAt 1 0)
      (extend x (parameters S.carrier r)) ↔ _
    rw [InternalSetNames.realize_nameAt]
    exact (nameCode_range S.carrier x).symm
  below_iff := by
    intro q p
    change Realize E (relAt 3 0 1)
      (extend q.val (extend p.val (parameters S.carrier r))) ↔ q ≤ p
    rw [realize_relAt]
    exact horder q p
  eqv_iff := by
    intro p a b
    change Realize E InternalSetNameForcing.eqvFormula
      (extend p.val (extend a.val (extend b.val (parameters S.carrier r)))) ↔ _
    rw [InternalSetNameForcing.realize_eqvFormula]
    rfl
  member_iff := by
    intro p a b
    change Realize E InternalSetNameForcing.memberFormula
      (extend p.val (extend a.val (extend b.val (parameters S.carrier r)))) ↔ _
    rw [InternalSetNameForcing.realize_memberFormula]
    exact InternalSetNameForcingFormulas.rawMemberOf_iff S r horder Subtype.val
      (InternalSetNameForcingFormulas.fullName_children hZF S)
      (InternalSetNameForcing.Eqv E S.carrier r) p a b

theorem realize_forcing (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (p : GroundPoset.Condition S) {n : ℕ} (a : Formula n)
    (env : Fin n → Name E S.carrier) :
    Realize E (language.translate a)
      (valuation (parameters S.carrier r) p.val (fun i => (env i).val)) ↔
      Forces (InternalSetNameForcing.atomic hZF S r horder) p a env :=
  realize_translate (representation hZF S r horder) p a env

theorem truth (hZF : ZFModel E) (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (GroundPoset.Condition S)) (hG : GroundPoset.Generic S G)
    {n : ℕ} (a : Formula n) (env : Fin n → Name E S.carrier) :
    Realize (relation (InternalSetNameForcing.atomic hZF S r horder) G hG.filter) a
      (fun i => nameClass (InternalSetNameForcing.atomic hZF S r horder)
        G hG.filter (env i)) ↔
      ∃ p ∈ G, Forces (InternalSetNameForcing.atomic hZF S r horder) p a env :=
  GroundForcing.truth hZF (representation hZF S r horder) G hG a env

theorem exists_generic_with_truth [Countable M] (hZF : ZFModel E)
    (S : GroundPoset.Poset E) (r : M)
    (horder : ∀ q p : GroundPoset.Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (p : GroundPoset.Condition S) :
    ∃ (G : Set (GroundPoset.Condition S)) (hG : GroundPoset.Generic S G), p ∈ G ∧
      ∀ (n : ℕ) (a : Formula n) (env : Fin n → Name E S.carrier),
        Realize (relation (InternalSetNameForcing.atomic hZF S r horder) G hG.filter) a
          (fun i => nameClass (InternalSetNameForcing.atomic hZF S r horder)
            G hG.filter (env i)) ↔
          ∃ q ∈ G, Forces (InternalSetNameForcing.atomic hZF S r horder) q a env :=
  GroundForcing.exists_generic_with_truth hZF (representation hZF S r horder) p

/-- An actual set coding reverse inclusion on the given condition set. -/
noncomputable def inclusionOrder (hZF : ZFModel E) (P : M) : M :=
  graph hZF (InternalFunctionFormulas.subsetFormula.rename (binaryVars 1 0))
    Fin.elim0 P P

theorem rel_inclusionOrder (hZF : ZFModel E) (P q p : M) :
    Rel E (inclusionOrder hZF P) q p ↔ E q P ∧ E p P ∧ Subset E p q := by
  rw [inclusionOrder, rel_graph hZF, realize_rename, realize_subsetFormula]
  rfl

theorem partial_order_representation (hZF : ZFModel E) (A B κ : M)
    (q p : InternalForcing.Condition hZF A B κ) :
    Rel E (inclusionOrder hZF (InternalForcing.poset hZF A B κ).carrier)
      q.val p.val ↔ q ≤ p := by
  rw [rel_inclusionOrder]
  exact ⟨fun h => h.2.2, fun h => ⟨q.property, p.property, h⟩⟩

noncomputable def partialAtomic (hZF : ZFModel E) (A B κ : M) :
    AtomicForcing (InternalForcing.Condition hZF A B κ)
      (Name E (InternalForcing.poset hZF A B κ).carrier) :=
  InternalSetNameForcing.atomic hZF (InternalForcing.poset hZF A B κ)
    (inclusionOrder hZF (InternalForcing.poset hZF A B κ).carrier)
    (partial_order_representation hZF A B κ)

theorem partial_representation (hZF : ZFModel E) (A B κ : M) :
    Representation language E
      (parameters (InternalForcing.poset hZF A B κ).carrier
        (inclusionOrder hZF (InternalForcing.poset hZF A B κ).carrier))
      (partialAtomic hZF A B κ) Subtype.val Subtype.val :=
  representation hZF (InternalForcing.poset hZF A B κ)
    (inclusionOrder hZF (InternalForcing.poset hZF A B κ).carrier)
    (partial_order_representation hZF A B κ)

end Boffa.InternalSetNameRepresentation
