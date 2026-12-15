import Boffa.BerkeleyWCodeBase

/-! The three clauses of the encoder and the tagged record decoder of Lemma 5,
as first-order relations in the ground model. -/
namespace Berkeley.WCode

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalGraphRecords
  InternalFiniteOrbits InternalRankedRecords InternalCumulativeHierarchy
  InternalFiniteSequences InternalTupleTransport InternalFunctionUpdates
  InternalDisplacement InternalSequenceOrder SequenceCompactness

variable {W : Type} {E : W → W → Prop} (hz : ZFModel E)

noncomputable def space (V U : W) : W :=
  product hz (power hz V) (finiteSequences hz U)

theorem mem_space (V U x : W) : E x (space hz V U) ↔
    ∃ B a, x = orderedPair hz B a ∧ Subset E B V ∧ IsFiniteSequence E a U := by
  simp only [space, mem_product, mem_power, mem_finiteSequences]
  constructor
  · rintro ⟨B,hB,a,ha,rfl⟩
    exact ⟨B,a,rfl,hB,ha⟩
  · rintro ⟨B,a,rfl,hB,ha⟩
    exact ⟨B,hB,a,ha,rfl⟩

theorem pair_mem (V U B a : W) : E (orderedPair hz B a) (space hz V U) ↔
    Subset E B V ∧ IsFiniteSequence E a U := by
  simp only [mem_space,orderedPair_eq_iff]
  exact ⟨fun ⟨_,_,⟨rfl,rfl⟩,h⟩ => h,fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩⟩

def recAt {n} (p a b R T : Fin n) : Formula n :=
  recordFormula.rename (extend p (extend a (extend b (binaryVars R T))))

theorem rec_spec {n} (p a b R T : Fin n) (v : Fin n → W) :
    Realize E (recAt p a b R T) v ↔ Record hz (v R) (v T) (v a) (v b) (v p) := by
  rw [recAt,realize_rename,← realize_recordFormula]
  have he :
      (fun i => v (extend p (extend a (extend b (binaryVars R T))) i)) =
        extend (v p) (extend (v a) (extend (v b) (extend (v R) (extend (v T) Fin.elim0)))) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    refine Fin.cases rfl (fun m => ?_) l
    exact Fin.cases rfl (fun o => Fin.elim0 o) m
  rw [he]

def Accept (R T H b B a : W) : Prop :=
  ∃ p, Rel E H B p ∧ Record hz R T a b p

def Mark (R T s H b B a : W) : Prop :=
  (IsDomain E B b ∧ IsDomain E (empty hz) a) ∨
  (IsDomain E (succ hz (empty hz)) a ∧
    ((B = empty hz ∧ ∃ d, E d H ∧ ColorSample E T a (empty hz) (orderedPair hz s d)) ∨
     (∃ i, B = succ hz i ∧ EdgeSample E R a b (empty hz) i)))

/-- Inputs y,x,R,T. First unpack the tags and the two tuples. -/
def acceptFormula : Formula 4 :=
  ((orderedPairAt 4 3 2).and ((orderedPairAt 5 1 0).and
    ((relAt 4 2 0).and (recAt 0 1 3 7 8)).exists_)).exists_.exists_.exists_.exists_

/-- Inputs y,x,R,T,s,zero,one. -/
def markFormula : Formula 7 :=
  let col : Formula 11 := ((Formula.member 0 4).and ((orderedPairAt 0 10 1).and
    (colorSampleAt 9 2 11 0)).exists_).exists_
  let edge : Formula 11 := ((successorAt 2 0).and (edgeSampleAt 7 1 3 10 0)).exists_
  let body := ((domainAt 1 2).and (domainAt 9 0)).or
    ((domainAt 10 0).and (((Formula.equal 1 9).and col).or edge))
  ((orderedPairAt 4 3 2).and ((orderedPairAt 5 1 0).and body)).exists_.exists_.exists_.exists_

noncomputable def decoder (R T A B : W) : W :=
  graph hz acceptFormula (params2 R T) B A

noncomputable def encoder (R T s A B : W) : W :=
  graph hz markFormula (extend R (extend T (extend s (params2 (empty hz) (succ hz (empty hz)))))) B A

theorem rel_decode (R T : W) {A Z H b B a : W}
    (hy : E (orderedPair hz H b) Z) (hx : E (orderedPair hz B a) A) :
    Rel E (decoder hz R T A Z) (orderedPair hz H b) (orderedPair hz B a) ↔
      Accept hz R T H b B a := by
  rw [decoder,rel_graph,and_iff_right hy,and_iff_right hx]
  simp only [acceptFormula,realize_exists,realize_and,realize_orderedPairAt,
    isOrderedPair_iff hz,realize_relAt,rec_spec hz]
  change (∃ h c d e, orderedPair hz H b = orderedPair hz h c ∧
    orderedPair hz B a = orderedPair hz d e ∧ Accept hz R T h c d e) ↔ _
  simp only [orderedPair_eq_iff]
  exact ⟨fun ⟨_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,h⟩ => h,fun h => ⟨_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,h⟩⟩

theorem rel_encode (R T s : W) {A Z H b B a : W}
    (hy : E (orderedPair hz H b) Z) (hx : E (orderedPair hz B a) A) :
    Rel E (encoder hz R T s A Z) (orderedPair hz H b) (orderedPair hz B a) ↔
      Mark hz R T s H b B a := by
  rw [encoder,rel_graph,and_iff_right hy,and_iff_right hx]
  simp only [markFormula,realize_exists,realize_and,realize_or,realize_orderedPairAt,
    isOrderedPair_iff hz,realize_domainAt,realize_colorSampleAt,realize_edgeSampleAt,
    realize_successorAt,isSuccessor_iff hz,Realize,exists_eq_left]
  change (∃ h c d e, orderedPair hz H b = orderedPair hz h c ∧
    orderedPair hz B a = orderedPair hz d e ∧
      ((IsDomain E d c ∧ IsDomain E (empty hz) e) ∨
      (IsDomain E (succ hz (empty hz)) e ∧
        ((d = empty hz ∧ ∃ v, E v h ∧ ∃ t, t = orderedPair hz s v ∧ ColorSample E T e (empty hz) t) ∨
         (∃ i, d = succ hz i ∧ EdgeSample E R e c (empty hz) i))))) ↔ _
  simp only [orderedPair_eq_iff,exists_eq_left,Mark]
  exact ⟨fun ⟨_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,h⟩ => h,fun h => ⟨_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,h⟩⟩

end Berkeley.WCode
