import Boffa.BerkeleyWGroupLift
import Boffa.BerkeleyWForceGraph
import Boffa.BerkeleySymmetric

/-! Definability, faithfulness and order preservation of the condition
action. These graphs are the internal indices for name permutations. -/

namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalRelationOperations InternalWellOrdering InternalFiniteSets
  InternalFiniteSequences WForce WMarginal GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop} {hz : ZFModel E}
  {J C D F κ : M} {d : Diagram hz}

def renameAt {n} (C a b : Fin n) : Formula n :=
  .exists_ (.exists_ (.exists_ (.exists_
    (.and (orderedPairAt a.succ.succ.succ.succ 3 2)
      (.and (orderedPairAt b.succ.succ.succ.succ 1 0)
        (.and (.all (.all (.implies (relAt C.succ.succ.succ.succ.succ.succ 1 0)
          (.iff (.member 1 5) (.member 0 3)))))
          (.all (.all (.all (.all (.implies (relAt C.succ.succ.succ.succ.succ.succ.succ.succ 3 2)
            (.implies (relAt C.succ.succ.succ.succ.succ.succ.succ.succ 1 0)
              (.iff (relAt 6 3 1) (relAt 4 2 0))))))))))))))

theorem rename_spec (hz : ZFModel E) {n} (C a b : Fin n) (e : Fin n → M) :
    Realize E (renameAt C a b) e ↔ Rename hz (e C) (e a) (e b) := by
  simp only [renameAt,realize_exists,realize_and,realize_orderedPairAt,isOrderedPair_iff hz,
    Realize,realize_relAt,realize_iff,Rename,Renames]
  rfl

def rowsAt {n} (C f : Fin n) : Formula n :=
  .all (.all (.implies (relAt f.succ.succ 1 0) (rowAt C.succ.succ 1 0)))

theorem rows_spec {n} (C f : Fin n) (e : Fin n → M) :
    Realize E (rowsAt C f) e ↔ Rows E (e C) (e f) := by
  simp only [rowsAt,Realize,realize_relAt,row_spec,Rows]
  rfl

def moveFormula : Formula 5 :=
  .or (.and (.equal 0 4) (.equal 1 4))
    (.exists_ (.exists_ (.exists_ (.exists_ (.exists_ (.exists_ (.exists_
      (.and (codeAt 7 6 5 4) (.and (codeAt 8 3 2 1) (.and (.member 6 10) (.and (.member 3 10)
        (.and (renameAt 9 6 3) (.and (rowsAt 9 0)
          (.and (seqMapAt 0 5 2) (imageTreeAt 0 4 1)))))))))))))))

theorem move_spec (d : Diagram hz) (p q C : M) :
    Realize E moveFormula (extend p (extend q (extend C (params2 d.O (empty hz))))) ↔
    Move hz d C p q := by
  simp only [moveFormula,realize_or,realize_and,realize_exists,Realize,realize_codeAt hz,
    rename_spec hz,rows_spec,realize_seqMapAt,realize_imageTreeAt,Move]
  rfl

noncomputable def motion (d : Diagram hz) (C : M) : M :=
  graph hz moveFormula (extend C (params2 d.O (empty hz))) d.poset.carrier d.poset.carrier

theorem motion_spec (d : Diagram hz) (C p q : M) :
    Rel E (motion d C) p q ↔ E p d.poset.carrier ∧ E q d.poset.carrier ∧ Move hz d C p q := by
  rw [motion,rel_graph,move_spec]

theorem motion_rel (d : Diagram hz) (C : M) :
    IsRelation E (motion d C) d.poset.carrier d.poset.carrier := graph_relation hz _ _ _ _

def motionAt {n} (P O e C F : Fin n) : Formula n :=
  .and (relationFormula.rename (ternaryVars F P P))
    (.all (.all (.iff (relAt F.succ.succ 1 0)
      (.and (.member 1 P.succ.succ) (.and (.member 0 P.succ.succ)
        (moveFormula.rename (extend 1 (extend 0 (extend C.succ.succ
          (extend O.succ.succ (extend e.succ.succ Fin.elim0)))))))))))

theorem motionAt_spec (d : Diagram hz) {n} (P O e C F : Fin n) (v : Fin n → M)
    (hp : v P = d.poset.carrier) (ho : v O = d.O) (he : v e = empty hz) :
    Realize E (motionAt P O e C F) v ↔ v F = motion d (v C) := by
  have ev (p q : M) :
      (fun i => extend q (extend p v) (extend 1 (extend 0 (extend C.succ.succ
        (extend O.succ.succ (extend e.succ.succ Fin.elim0)))) i)) =
        extend p (extend q (extend (v C) (params2 d.O (empty hz)))) := by
    rw [←ho,←he]
    funext i
    fin_cases i <;> rfl
  simp only [motionAt,realize_and,realize_rename,realize_relationFormula,Realize,
    realize_iff,realize_relAt,ev,move_spec]
  change IsRelation E (v F) (v P) (v P) ∧ (∀ p q, Rel E (v F) p q ↔
    E p (v P) ∧ E q (v P) ∧ Move hz d (v C) p q) ↔ _
  rw [hp]
  exact ⟨fun h => graph_ext hz h.1 (motion_rel d _) (fun p q =>
    (h.2 p q).trans (motion_spec _ _ _ _).symm),fun h => h ▸ ⟨motion_rel d _,motion_spec d _⟩⟩

variable (o : Orders hz J d) (v : Properties hz κ d)
include o v

theorem motion_bij (hc : IsBijection E C J J) :
    IsBijection E (motion d C) d.poset.carrier d.poset.carrier := by
  have sp := motion_spec d C
  refine ⟨⟨⟨⟨motion_rel d C,?_⟩,?_⟩,?_⟩,?_⟩
  · intro p q r h k
    obtain ⟨hp,hq,h⟩ := (sp _ _).mp h
    obtain ⟨_,hr,k⟩ := (sp _ _).mp k
    exact h.unique o v hc hp hq hr k
  · intro p hp
    obtain ⟨q,hq,h⟩ := move_exists o v hc hp
    exact ⟨q,(sp _ _).mpr ⟨hp,hq,h⟩⟩
  · intro p q r h k
    obtain ⟨hp,hr,h⟩ := (sp _ _).mp h
    obtain ⟨hq,_,k⟩ := (sp _ _).mp k
    exact (h.inv hc hp hr).unique o v (inverse_bijection hz hc) hr hp hq (k.inv hc hq hr)
  · intro q hq
    obtain ⟨p,hp,h⟩ := move_exists o v (inverse_bijection hz hc) hq
    have eq : inverse hz (inverse hz C J J) J J = C := by
      apply graph_ext hz (inverse_bijection hz (inverse_bijection hz hc)).1.1.1.1 hc.1.1.1.1
      intro i j
      rw [rel_inverse hz (inverse_bijection hz hc).1.1.1.1,rel_inverse hz hc.1.1.1.1]
    have m := h.inv (inverse_bijection hz hc) hq hp
    rw [eq] at m
    exact ⟨p,(sp _ _).mpr ⟨hp,hq,m⟩⟩

theorem motion_inj (hc : IsBijection E C J J) (hd : IsBijection E D J J)
    (he : motion d C = motion d D) : C = D := by
  apply graph_ext hz hc.1.1.1.1 hd.1.1.1.1
  intro i j
  by_cases hi : E i J
  · have hs : WMarginal.Small hz J (singleton hz i) :=
      ⟨of_finite hz (InternalGraphNeighborhoods.finite_singleton hz i),
        fun x hx => (mem_singleton hz _ _).mp hx ▸ hi⟩
    obtain ⟨a,ha,ea⟩ := o.exists_order hs ⟨i,(mem_singleton hz _ _).mpr rfl⟩
    obtain ⟨t,T,hT⟩ := d.nonempty_tree ha
    have hp := (d.mem_code a t T).mpr ⟨ha,hT⟩
    obtain ⟨q,hq,h⟩ := move_exists o v hc hp
    have h' := (motion_spec d C _ _).mpr ⟨hp,hq,h⟩
    rw [he] at h'
    obtain ⟨_,_,k⟩ := (motion_spec d D _ _).mp h'
    obtain ⟨b,s,S,rfl,hb,h1⟩ := h.view
    obtain ⟨h2,_⟩ := k.decode hp hq
    have ai : E i (d.Dom a) := ea.symm ▸ (mem_singleton hz _ _).mpr rfl
    constructor
    · intro ij
      obtain ⟨k,kj⟩ := hd.2 _ (rel_typed hz hc.1.1.1.1 ij).2
      have hk := (h2.dom o ha hb kj).mpr ((h1.dom o ha hb ij).mp ai)
      rw [ea,mem_singleton hz] at hk
      exact hk ▸ kj
    · intro ij
      obtain ⟨k,kj⟩ := hc.2 _ (rel_typed hz hd.1.1.1.1 ij).2
      have hk := (h1.dom o ha hb kj).mpr ((h2.dom o ha hb ij).mp ai)
      rw [ea,mem_singleton hz] at hk
      exact hk ▸ kj
  · exact iff_of_false (fun ij => hi (rel_typed hz hc.1.1.1.1 ij).1)
      (fun ij => hi (rel_typed hz hd.1.1.1.1 ij).1)

end Berkeley.WGroup
