import Boffa.InternalTreePureDecision
import Boffa.InternalSetNameChoice

/-! The actual full-name forcing presentation of the ultrafilter tree
poset, including ordinary Choice in its generic quotient and pure
decision for every standard formula with arbitrary actual names. -/
namespace Boffa.InternalTreeNameForcing

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalRelationOperations InternalFiniteSequences
  InternalHistoryInvariant InternalFreeUltrafilter InternalUltrafilterTrees
  InternalTreePureDecision InternalChoice GroundPoset ForcingSemantics ForcingTranslation

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def forcing (hz : ZFModel E) (U : M) : GroundPoset.Poset E :=
  Classical.choose (exists_treePoset hz (omega hz) U (nodes hz (omega hz)))

variable (hz : ZFModel E) (U : M)
local notation "w" => omega hz
local notation "S" => nodes hz w
local notation "P" => forcing hz U

theorem condition_spec (p : M) :
    E p (P).carrier ↔ ∃ t T, IsOrderedPair E p t T ∧ IsTree E w U S t T :=
  (Classical.choose_spec (exists_treePoset hz w U S)).1 p

theorem below_spec (p q : M) : (P).below p q ↔ InternalUltrafilterTrees.Below E p q :=
  (Classical.choose_spec (exists_treePoset hz w U S)).2 p q

def belowFormula : Formula 2 :=
  ((orderedPairAt 4 3 2).and ((orderedPairAt 5 1 0).and
    ((subsetAt 1 3).and (subsetAt 2 0)))).exists_.exists_.exists_.exists_

theorem realize_belowFormula (env : Fin 2 → M) :
    Realize E belowFormula env ↔ InternalUltrafilterTrees.Below E (env 0) (env 1) := by
  simp only [belowFormula,InternalUltrafilterTrees.Below,realize_exists,realize_and,
    realize_orderedPairAt,realize_subsetAt]
  rfl

noncomputable def orderGraph : M :=
  graph hz belowFormula Fin.elim0 (P).carrier (P).carrier

theorem order_spec (p q : Condition P) : Rel E (orderGraph hz U) p.val q.val ↔ p ≤ q := by
  rw [orderGraph,rel_graph hz,realize_belowFormula,le_iff_below,below_spec hz U p.val q.val]
  exact ⟨fun h => h.2.2,fun h => ⟨p.property,q.property,h⟩⟩

noncomputable def ofTree {t T : M} (h : IsTree E w U S t T) : Condition P :=
  ⟨orderedPair hz t T,(condition_spec hz U _).mpr
    ⟨t,T,(isOrderedPair_iff hz _ _ _).mpr rfl,h⟩⟩

theorem read_condition (p : Condition P) :
    ∃ t T, ∃ h : IsTree E w U S t T, p = ofTree hz U h := by
  obtain ⟨t,T,hp,h⟩ := (condition_spec hz U _).mp p.property
  exact ⟨t,T,h,Subtype.ext ((isOrderedPair_iff hz _ _ _).mp hp)⟩

theorem le_ofTree {t T s Q : M} (h : IsTree E w U S t T) (g : IsTree E w U S s Q) :
    ofTree hz U g ≤ ofTree hz U h ↔ Stronger E s Q t T := by
  rw [le_iff_below,below_spec hz U]
  change InternalUltrafilterTrees.Below E (orderedPair hz s Q) (orderedPair hz t T) ↔ _
  simp only [InternalUltrafilterTrees.Below,isOrderedPair_iff hz,orderedPair_eq_iff]
  constructor
  · rintro ⟨s',Q',t',T',⟨rfl,rfl⟩,⟨rfl,rfl⟩,hs,hQ⟩
    exact ⟨hs,hQ⟩
  · rintro ⟨hs,hQ⟩
    exact ⟨s,Q,t,T,⟨rfl,rfl⟩,⟨rfl,rfl⟩,hs,hQ⟩

noncomputable def top (hU : Free E w U) : Condition P := ofTree hz U (full_tree hz hU)

theorem le_top (hU : Free E w U) (p : Condition P) : p ≤ top hz U hU := by
  obtain ⟨t,T,h,rfl⟩ := read_condition hz U p
  exact (le_ofTree hz U (full_tree hz hU) h).mpr
    ⟨fun x hx => False.elim (mem_empty hz x hx),h.typed⟩

noncomputable def atomic : AtomicForcing (Condition P) (InternalSetNames.Name E (P).carrier) :=
  InternalSetNameForcing.atomic hz P (orderGraph hz U) (order_spec hz U)

theorem zfcModel (hc : Choice E) (hU : Free E w U)
    (G : Set (Condition P)) (hG : Generic P G) :
    ZFCModel (GenericQuotient.relation (atomic hz U) G hG.filter) :=
  InternalSetNameChoice.zfcModel hz hc P (orderGraph hz U) (order_spec hz U)
    (top hz U hU) (le_top hz U hU) G hG

theorem pure_forces (hc : Choice E) (hU : Free E w U)
    {n : ℕ} (φ : Formula n) (env : Fin n → InternalSetNames.Name E (P).carrier)
    {t T : M} (hT : IsTree E w U S t T) :
    ∃ Q, ∃ hQ : IsTree E w U S t Q, Subset E Q T ∧
      Decision (atomic hz U) φ env (ofTree hz U hQ) := by
  let params := InternalSetNameRepresentation.parameters (P).carrier (orderGraph hz U)
  let repr := InternalSetNameRepresentation.representation hz P (orderGraph hz U) (order_spec hz U)
  have code (ψ : Formula n) : ∃ D, ∀ p : Condition P,
      E p.val D ↔ Forces (atomic hz U) p ψ env := by
    let values : Fin (2 + n) → M := Fin.addCases params (fun i => (env i).val)
    obtain ⟨D,_,h⟩ := GroundPoset.exists_code_of_definable hz P
      (InternalSetNameRepresentation.language.translate ψ) values
      (fun p => Forces (atomic hz U) p ψ env) (fun p => (realize_translate repr p ψ env).symm)
    exact ⟨D,h⟩
  have regular (ψ : Formula n) (D : M)
      (h : ∀ p : Condition P, E p.val D ↔ Forces (atomic hz U) p ψ env) :
      RegularCode hz w U S D := by
    constructor
    · intro t T s Q ht hs hst htD
      exact (h (ofTree hz U hs)).mpr (forces_mono (atomic hz U) ((le_ofTree hz U ht hs).mpr hst)
        ψ env ((h (ofTree hz U ht)).mp htD))
    · intro t T ht htD
      apply (h (ofTree hz U ht)).mpr
      apply forces_stable (atomic hz U) ψ env
      intro q hq
      obtain ⟨s,Q,hs,rfl⟩ := read_condition hz U q
      obtain ⟨r,R,hr,hbelow,hrD⟩ := htD s Q hs ((le_ofTree hz U ht hs).mp hq)
      exact ⟨ofTree hz U hr,(le_ofTree hz U hs hr).mpr hbelow,(h (ofTree hz U hr)).mp hrD⟩
  obtain ⟨D₀,h₀⟩ := code φ
  obtain ⟨D₁,h₁⟩ := code φ.neg
  obtain ⟨Q,hQ,hsub,hD⟩ := pure_decision hz hc hU hT
    (fun x hx => ((mem_nodes hz w x).mp hx).1) (regular φ D₀ h₀) (regular φ.neg D₁ h₁) (by
      intro x Q hQ hbelow
      obtain ⟨q,hq,hdec⟩ := decision_dense (atomic hz U) φ env (ofTree hz U hQ)
      obtain ⟨y,T,hy,rfl⟩ := read_condition hz U q
      exact ⟨y,T,hy,(le_ofTree hz U hQ hy).mp hq,
        hdec.elim (fun h => Or.inl ((h₀ (ofTree hz U hy)).mpr h))
          (fun h => Or.inr ((h₁ (ofTree hz U hy)).mpr h))⟩)
  exact ⟨Q,hQ,hsub,hD.elim (fun h => Or.inl ((h₀ (ofTree hz U hQ)).mp h))
    (fun h => Or.inr ((h₁ (ofTree hz U hQ)).mp h))⟩

end Boffa.InternalTreeNameForcing
