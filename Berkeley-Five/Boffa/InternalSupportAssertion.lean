import Boffa.InternalTupleAction
import Boffa.InternalCopiedTuples
import Boffa.InternalRowIndexFootprint

namespace Boffa.InternalSupportAssertion
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalSetNames InternalGraphCopy InternalTupleTransport
  InternalPackedTermEvaluation InternalNameRelations

universe u
variable {M : Type u} {E : M → M → Prop}

def Sequence (E : M → M → Prop) (s : M) : Prop := ∃ X, IsFiniteSequence E s X

def seqAt {n : ℕ} (s : Fin n) : Formula n :=
  (finiteSequenceFormula.rename (binaryVars s.succ 0)).exists_

theorem seq_spec {n : ℕ} (s : Fin n) (v : Fin n → M) :
    Realize E (seqAt s) v ↔ Sequence E (v s) := by
  simp only [seqAt,realize_exists,realize_rename,realize_finiteSequenceFormula]
  rfl

def tupleAt {n : ℕ} (f s t : Fin n) : Formula n :=
  tupleFormula.rename (ternaryVars s t f)

theorem tuple_spec {n : ℕ} (f s t : Fin n) (v : Fin n → M) :
    Realize E (tupleAt f s t) v ↔ TupleImage E (v f) (v s) (v t) := by
  simp only [tupleAt,realize_rename,realize_tupleFormula]
  rfl

def Graph (E : M → M → Prop) (V f R B L A : M) : Prop :=
  ∃ d c w, IsRelation E d V V ∧ IsRelation E c V L ∧
    (∀ x y, Rel E d x y ↔ EdgeImage E f R x y) ∧
    (∀ x y, Rel E c x y ↔ ColorImage E f B x y) ∧
    IsOrderedPair E w d c ∧ IsOrderedPair E A V w

-- [V,f,R,B,L,A] under [w,c,d]
def graphFormula : Formula 6 :=
  ((relationAt 2 3 3).and ((relationAt 1 3 7).and
    ((Formula.all (.all ((relAt 4 1 0).iff (edgeFormula.rename (fourVars 1 0 6 7))))).and
    ((Formula.all (.all ((relAt 3 1 0).iff (colorFormula.rename (fourVars 1 0 6 8))))).and
    ((orderedPairAt 0 2 1).and (orderedPairAt 8 3 0)))))).exists_.exists_.exists_

theorem graph_spec (v : Fin 6 → M) :
    Realize E graphFormula v ↔ Graph E (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  simp only [graphFormula,realize_exists,realize_and,realize_relationAt,Realize,realize_iff,
    realize_relAt,realize_rename,realize_edgeFormula,realize_colorFormula,realize_orderedPairAt]
  rfl

theorem graph_eq (hZF : ZFModel E) {I V f R B L A : M}
    (hf : IsRelation E f I V) (hb : IsRelation E B I L) :
    Graph E V f R B L A ↔ A = graphCode hZF V (edges hZF f R V) (colors hZF f B V L) := by
  constructor
  · rintro ⟨d,c,w,hd,hc,hd',hc',hw,ha⟩
    have ed := graph_ext hZF hd (edges_relation hZF f R V)
      (fun x y => (hd' x y).trans (rel_edges hZF hf R x y).symm)
    have ec := graph_ext hZF hc (colors_relation hZF f B V L)
      (fun x y => (hc' x y).trans (rel_colors hZF hf hb x y).symm)
    rw [(isOrderedPair_iff hZF _ _ _).mp ha,(isOrderedPair_iff hZF _ _ _).mp hw,ed,ec]
    rfl
  · rintro rfl
    exact ⟨_,_,_,edges_relation hZF f R V,colors_relation hZF f B V L,rel_edges hZF hf R,
      rel_colors hZF hf hb,(isOrderedPair_iff hZF _ _ _).mpr rfl,
      (isOrderedPair_iff hZF _ _ _).mpr rfl⟩

def Trace (E : M → M → Prop) (f X Y z : M) : Prop :=
  ∀ u, E u X → (E u Y ↔ ∃ v, E v z ∧ Sequence E v ∧ TupleImage E f u v)

def traceFormula : Formula 4 :=
  .all ((Formula.member 0 2).implies ((Formula.member 0 3).iff
    ((Formula.member 0 5).and ((seqAt 0).and (tupleAt 2 1 0))).exists_))

theorem trace_spec (v : Fin 4 → M) :
    Realize E traceFormula v ↔ Trace E (v 0) (v 1) (v 2) (v 3) := by
  simp only [traceFormula,Realize,realize_iff,realize_exists,realize_and,seq_spec,tuple_spec]
  rfl

def Assertion (E : M → M → Prop) (V f R B L rows b code X Y : M) : Prop :=
  ∃ A s z, Graph E V f R B L A ∧ Sequence E s ∧ TupleImage E rows b s ∧
    Eval E A code s z ∧ Trace E f X Y z

-- [z,s,A,V,f,R,B,L,rows,b,code,X,Y]
def assertionFormula : Formula 10 :=
  ((graphFormula.rename (extend 3 (extend 4 (extend 5 (ternaryVars 6 7 2))))).and
    ((seqAt 1).and ((tupleAt 8 9 1).and ((evalAt 2 10 1 0).and
      (traceFormula.rename (fourVars 4 11 12 0)))))).exists_.exists_.exists_

theorem assertion_spec (v : Fin 10 → M) :
    Realize E assertionFormula v ↔ Assertion E (v 0) (v 1) (v 2) (v 3) (v 4)
      (v 5) (v 6) (v 7) (v 8) (v 9) := by
  simp only [assertionFormula,realize_exists,realize_and,realize_rename,graph_spec,
    seq_spec,tuple_spec,realize_evalAt,trace_spec]
  rfl

end Boffa.InternalSupportAssertion
