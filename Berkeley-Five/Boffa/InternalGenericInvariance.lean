import Boffa.InternalWeakHomogeneity
import Boffa.InternalClassRelativization

namespace Boffa.InternalGenericInvariance

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalFullNameDecisions InternalNoNewSubsets InternalCopiedGraph
  InternalSupportAssertion InternalManuscriptAction GenericQuotient ForcingSemantics
  InternalClassRelativization InternalConstructibleClass

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E) (hc : Choice E) (I : M) (R B L : M)
local notation "S" => InternalManuscriptDecisions.forcing hz hc I
local notation "F" => atomic hz hc I

/-- Quantify the uniquely determined copied graph. Slots after the five
graph-construction names supply the old parameters of the assertion. -/
def graphStatement {n : ℕ} (φ : Formula (n+1)) : Formula (n+5) :=
  ((graphFormula.rename (extend 1 (extend 2 (extend 3 (ternaryVars 4 5 0))))).and
    (φ.rename (Fin.cases 0 (fun k => k.succ.succ.succ.succ.succ.succ)))).exists_

noncomputable def names {n : ℕ} (a : Fin n → M) : Fin (n+5) → Name hz hc I :=
  let c := checkName hz hc I
  extend (vertexSetName hz hc I) (extend (copyName hz hc I)
    (extend (c R) (extend (c B) (extend (c L) (fun i => c (a i))))))

variable (G : Set (Condition hz hc I)) (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hz hc I) G)
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => embedding hz hc I G hG
local notation "A" => copiedGraph hz hc I G hG R B L

theorem graphStatement_spec (hB : IsRelation E B I L) {n : ℕ}
    (φ : Formula (n+1)) (a : Fin n → M) :
    Realize EQ (graphStatement φ) (fun i => nameClass F G hG.filter (names hz hc I R B L a i)) ↔
      Realize EQ φ (extend A (fun i => j (a i))) := by
  simp only [graphStatement,realize_exists,realize_and,realize_rename,graph_spec]
  have hQ := InternalSetNameZF.manuscript_zfModel hz hc I G hG
  have eq z : Graph EQ (vertexSet hz hc I G hG) (copyFunction hz hc I G hG)
      (j R) (j B) (j L) z ↔ z = A :=
    graph_eq hQ (copy_function hz hc I G hG).1.1 ((initialEmbedding hz hc I G hG).map_relation hz hQ hB)
  have eq' (z : Q) :
      (fun i : Fin (n+1) => extend z
        (fun k => nameClass F G hG.filter (names hz hc I R B L a k))
        (Fin.cases 0 (fun k => k.succ.succ.succ.succ.succ.succ) i))
        = extend z (fun i => j (a i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [eq']
  change (∃ z, Graph EQ (vertexSet hz hc I G hG) (copyFunction hz hc I G hG)
    (j R) (j B) (j L) z ∧ Realize EQ φ (extend z (fun i => j (a i)))) ↔ _
  simp only [eq,exists_eq_left]

theorem graph_truth (hB : IsRelation E B I L) {n : ℕ}
    (φ : Formula (n+1)) (a : Fin n → M) :
    Realize EQ φ (extend A (fun i => j (a i))) ↔
      ∃ p ∈ G, Forces F p (graphStatement φ) (names hz hc I R B L a) :=
  (graphStatement_spec hz hc I R B L G hG hB φ a).symm.trans
    (truth hz hc I G hG _ _)

omit G hG in
theorem no_opposite_conditions [Countable M] (hB : IsRelation E B I L) {n : ℕ}
    (φ : Formula (n+1)) (a : Fin n → M) (p q : Condition hz hc I)
    (hp : Forces F p (graphStatement φ) (names hz hc I R B L a))
    (hq : Forces F q (graphStatement φ).neg (names hz hc I R B L a)) : False := by
  obtain ⟨C,D,π,l,hm,r,hrp,hrq⟩ := InternalWeakHomogeneity.move_to_compatible hz hc I p q R B
  obtain ⟨H,hH,hr⟩ := GroundPoset.exists_generic S r
  let σ := l.action.condition
  let G := σ.symm '' H
  have hd := InternalNameAssignments.definable S (order_representation hz hc I) l.sym
  have hG : GroundPoset.Generic S G := hH.transport hz σ.symm hd.symm
  let T := ForcingSymmetry.transport l.action G
  have hT := l.generic G hG
  have hpG : p ∈ G := ⟨σ p,hH.filter.upward _ hr _ hrp,σ.symm_apply_apply p⟩
  have hqT : q ∈ T := ⟨σ.symm q,⟨q,hH.filter.upward _ hr _ hrq,rfl⟩,σ.apply_symm_apply q⟩
  have hpos := (graph_truth hz hc I R B L G hG hB φ a).mpr ⟨p,hpG,hp⟩
  have hneg := (realize_neg _ _).mp ((truth hz hc I T hT (graphStatement φ).neg
    (names hz hc I R B L a)).mpr ⟨q,hqT,hq⟩)
  apply hneg
  apply (graphStatement_spec hz hc I R B L T hT hB φ a).mpr
  let iso := ForcingSymmetry.quotientIso l.action G hG.filter
  have ht := (realize_iso iso φ _).mpr hpos
  have hg : iso.toEquiv (copiedGraph hz hc I G hG R B L) = copiedGraph hz hc I T hT R B L := map_graph l G hG hm hB
  rw [map_extend,hg] at ht
  have he : (fun i => iso.toEquiv (embedding hz hc I G hG (a i))) =
      fun i => embedding hz hc I T hT (a i) := funext (fun i => map_old l G hG (a i))
  rw [he] at ht
  exact ht

theorem top_forces_graph [Countable M] (hB : IsRelation E B I L)
    {n : ℕ} (φ : Formula (n+1)) (a : Fin n → M) :
    Realize EQ φ (extend A (fun i => j (a i))) ↔
      Forces F (topCondition hz hc I) (graphStatement φ) (names hz hc I R B L a) := by
  classical
  constructor
  · intro ht
    obtain ⟨p,_,hp⟩ := (graph_truth hz hc I R B L G hG hB φ a).mp ht
    by_contra hn
    obtain ⟨q,_,hq⟩ := (not_forces_iff F _ _ _).mp hn
    exact no_opposite_conditions hz hc I R B L hB φ a p q hp hq
  · intro ht
    obtain ⟨p,hp⟩ := hG.filter.nonempty
    exact (graph_truth hz hc I R B L G hG hB φ a).mpr
      ⟨p,hp,forces_mono F (le_topCondition hz hc I p) _ _ ht⟩

/-- Truth about old parameters and the copied graph in the concrete hierarchy
has one forcing condition test, independent of the generic. -/
theorem top_forces_hierarchy [Countable M] (hB : IsRelation E B I L)
    {n : ℕ} (φ : Formula n) (a : Fin n → M) :
    RealizeIn EQ (InHierarchy EQ A) φ (fun i => j (a i)) ↔
      Forces F (topCondition hz hc I) (graphStatement (hierarchyFormula φ))
        (names hz hc I R B L a) :=
  (hierarchy_spec φ A _).symm.trans
    (top_forces_graph hz hc I R B L G hG hB (hierarchyFormula φ) a)

end Boffa.InternalGenericInvariance
