import Boffa.BerkeleyWGroupGraph
import Boffa.BerkeleyWGroupOver
import Boffa.BerkeleyWGroupLaws

/-! Internal condition permutations and their stabilizers. A key is the
ground graph of a condition permutation. The stored data consists of the
set of supports and the relation recording which keys fix which supports. -/

namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalRelationOperations InternalWellOrdering InternalFiniteSets
  WForce WMarginal GroundPoset

variable {M : Type} {E : M → M → Prop} {hz : ZFModel E}
  {I R B C D F κ g : M} {d : Diagram hz}

def Index (d : Diagram hz) (I R B F : M) : Prop :=
  ∃ C g, Over hz I R B C g ∧ F = motion d C

def Stabilizes (d : Diagram hz) (I R B F b : M) : Prop :=
  Small hz I b ∧ ∃ C g, Over hz I R B C g ∧ F = motion d C ∧ Fix E C b

def indexFormula : Formula 8 :=
  .exists_ (.exists_ (.and (overAt 3 4 5 6 1 0) (motionAt 7 8 9 1 2)))

def stabilizesFormula : Formula 9 :=
  .exists_ (.exists_ (.and (overAt 4 5 6 7 1 0)
    (.and (motionAt 8 9 10 1 3) (.all (.implies (.member 0 3) (relAt 2 0 0))))))

noncomputable def params (d : Diagram hz) (I R B : M) : Fin 7 → M :=
  extend I (extend (product hz I (omega hz)) (extend R
    (extend B (extend d.poset.carrier (params2 d.O (empty hz))))))

theorem index_spec (d : Diagram hz) (I R B F : M) :
    Realize E indexFormula (extend F (params d I R B)) ↔ Index d I R B F := by
  simp only [indexFormula,realize_exists,realize_and,Index]
  refine exists_congr (fun C => exists_congr (fun g => and_congr ?_ ?_))
  · exact over_spec hz _ _ _ _ _ _ _ rfl
  · exact motionAt_spec d _ _ _ _ _ _ rfl rfl rfl

theorem stabilizes_spec (d : Diagram hz) (I R B F b : M) :
    Realize E stabilizesFormula (extend b (extend F (params d I R B))) ↔
    ∃ C g, Over hz I R B C g ∧ F = motion d C ∧ Fix E C b := by
  simp only [stabilizesFormula,realize_exists,realize_and,Realize,realize_relAt]
  refine exists_congr (fun C => exists_congr (fun g => and_congr ?_ (and_congr ?_ Iff.rfl)))
  · exact over_spec hz _ _ _ _ _ _ _ rfl
  · exact motionAt_spec d _ _ _ _ _ _ rfl rfl rfl

theorem keys_exist (d : Diagram hz) (I R B : M) :
    ∃ K, ∀ F, E F K ↔ Index d I R B F := by
  obtain ⟨K,hK⟩ := hz.separation 7 indexFormula (params d I R B)
    (power hz (product hz d.poset.carrier d.poset.carrier))
  refine ⟨K,fun F => ?_⟩
  rw [hK,index_spec]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨C,_,_,rfl⟩ := h
  exact (mem_power hz _ _).mpr ((relation_iff_subset_product hz _ _ _).mp (motion_rel _ _))

noncomputable def keys (d : Diagram hz) (I R B : M) := (keys_exist d I R B).choose

theorem keys_spec (d : Diagram hz) (I R B F : M) :
    E F (keys d I R B) ↔ Index d I R B F := (keys_exist d I R B).choose_spec F

def supportTest : Formula 2 :=
  .exists_ (.exists_ (.and (orderedPairAt 3 1 0) (.member 2 1)))

def stabilizerTest : Formula 3 :=
  .exists_ (.exists_ (.and (orderedPairAt 4 1 0) (relAt 0 2 3)))

theorem data_exists (d : Diagram hz) (I R B : M) :
    ∃ data, (∀ b, Realize E supportTest (extend b (extend data Fin.elim0)) ↔ Small hz I b) ∧
      ∀ b F, Realize E stabilizerTest (extend b (extend F (extend data Fin.elim0))) ↔
        Stabilizes d I R B F b := by
  let J := product hz I (omega hz)
  obtain ⟨S,hS⟩ := hz.separation 2 (smallAt 1 2 0) (params2 (omega hz) J) (power hz J)
  have ss b : E b S ↔ Small hz I b := by
    rw [hS,small_spec hz _ _ _ _ I rfl rfl]
    exact ⟨And.right,fun h => ⟨(mem_power hz _ _).mpr h.2,h⟩⟩
  let A := graph hz stabilizesFormula (params d I R B) S (keys d I R B)
  have sa b F : Rel E A b F ↔ Stabilizes d I R B F b := by
    rw [rel_graph,ss,keys_spec d,stabilizes_spec,Stabilizes]
    exact and_congr_right fun _ => ⟨And.right,fun ⟨C,g,h,e,k⟩ =>
      ⟨⟨C,g,h,e⟩,C,g,h,e,k⟩⟩
  refine ⟨orderedPair hz S A,?_,?_⟩
  · intro b
    simp only [supportTest,realize_exists,realize_and,realize_orderedPairAt,Realize,isOrderedPair_iff hz]
    change (∃ s a, orderedPair hz S A = orderedPair hz s a ∧ E b s) ↔ _
    refine ⟨?_,fun h => ⟨S,A,rfl,(ss b).mpr h⟩⟩
    rintro ⟨s,a,e,h⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp e
    exact (ss b).mp h
  · intro b F
    simp only [stabilizerTest,realize_exists,realize_and,realize_orderedPairAt,
      realize_relAt,isOrderedPair_iff hz]
    change (∃ s a, orderedPair hz S A = orderedPair hz s a ∧ Rel E a b F) ↔ _
    refine ⟨?_,fun h => ⟨S,A,rfl,(sa b F).mpr h⟩⟩
    rintro ⟨s,a,e,h⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp e
    exact (sa b F).mp h

abbrev Key (d : Diagram hz) (I R B : M) := {F : M // E F (keys d I R B)}

theorem Key.index (k : Key d I R B) : Index d I R B k.val := (keys_spec _ _ _ _ _).mp k.property

noncomputable def key (d : Diagram hz) (h : Over hz I R B C g) : Key d I R B :=
  ⟨motion d C,(keys_spec _ _ _ _ _).mpr ⟨C,g,h,rfl⟩⟩

variable (o : Orders hz (product hz I (omega hz)) d) (v : Properties hz κ d)
include o v

theorem key_fix (h : Over hz I R B C g) (b : M) :
    Stabilizes d I R B (motion d C) b ↔ Small hz I b ∧ Fix E C b := by
  refine ⟨?_,fun ⟨hb,k⟩ => ⟨hb,C,g,h,rfl,k⟩⟩
  rintro ⟨hb,D,_,hd,e,k⟩
  obtain rfl := motion_inj o v h.2.1 hd.2.1 e
  exact ⟨hb,k⟩

theorem Key.bij (k : Key d I R B) :
    IsBijection E k.val d.poset.carrier d.poset.carrier := by
  obtain ⟨_,_,h,e⟩ := k.index
  rw [e]
  exact motion_bij o v h.2.1

noncomputable def perm (k : Key d I R B) : M ≃ M :=
  (permutation hz (k.bij o v)).choose

theorem perm_spec (k : Key d I R B) :
    (∀ x, E x d.poset.carrier → Rel E k.val x (perm o v k x)) ∧
    (∀ x y, Rel E k.val x y → perm o v k x = y) ∧
    (∀ x, ¬E x d.poset.carrier → perm o v k x = x) :=
  (permutation hz (k.bij o v)).choose_spec

theorem perm_mem (k : Key d I R B) {x : M} (hx : E x d.poset.carrier) :
    E (perm o v k x) d.poset.carrier :=
  (rel_typed hz (k.bij o v).1.1.1.1 ((perm_spec o v k).1 _ hx)).2

theorem perm_move {k : Key d I R B} (e : k.val = motion d C)
    {x : M} (hx : E x d.poset.carrier) : Move hz d C x (perm o v k x) := by
  have h := (perm_spec o v k).1 _ hx
  rw [e] at h
  exact ((motion_spec _ _ _ _).mp h).2.2

theorem perm_key (h : Over hz I R B C g) {x : M} (hx : E x d.poset.carrier) :
    Move hz d C x (perm o v (key d h) x) := perm_move o v rfl hx

theorem perm_law (k : Key d I R B) :
    InternalNameAssignments.Symmetry E d.poset.carrier d.orderGraph k.val (perm o v k) := by
  obtain ⟨C,g,h,e⟩ := k.index
  have hf := perm_spec o v k
  refine ⟨⟨fun x hx => perm_mem o v k hx,?_⟩,?_,?_⟩
  · intro x y hx _
    exact ⟨fun h => (hf.2.1 _ _ h).symm,fun eq => eq.symm ▸ hf.1 _ hx⟩
  · intro y hy
    obtain ⟨x,hx⟩ := (k.bij o v).2 _ hy
    rw [← hf.2.1 _ _ hx,Equiv.symm_apply_apply]
    exact (rel_typed hz (k.bij o v).1.1.1.1 hx).1
  · intro p q hp hq
    have hp' := perm_mem o v k hp
    have hq' := perm_mem o v k hq
    have mp := perm_move o v e hp
    have mq := perm_move o v e hq
    exact (d.order_representation ⟨_,hp'⟩ ⟨_,hq'⟩).trans
      ((show d.poset.below (perm o v k p) (perm o v k q) ↔ d.poset.below p q from
        ⟨(mp.inv h.2.1 hp hp').mono o v (inverse_bijection hz h.2.1) hp' hq' hp hq
          (mq.inv h.2.1 hq hq'),mp.mono o v h.2.1 hp hq hp' hq' mq⟩).trans
        (d.order_representation ⟨_,hp⟩ ⟨_,hq⟩).symm)

end Berkeley.WGroup
