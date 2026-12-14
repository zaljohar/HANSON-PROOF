import Boffa.InternalRecordTransport
import Boffa.InternalSequenceCons

/-! The uniform decoder uses only the copied graph, the tail index,
and the input tuple consisting of a label followed by its support. -/
namespace Boffa.InternalGraphDecoder

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalFiniteSequences InternalOmega InternalSequenceCons InternalGraphRecords
  InternalRelationOperations InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

def Reads (hz : ZFModel E) (R T t V c a : M) : Prop :=
  ∃ z b H label r, Cons E c z b ∧ IsFiniteSequence E b V ∧ Rel E T z label ∧
    IsOrderedPair E label t H ∧ E r H ∧ Record hz R T a b r

def readsFormula : Formula 6 :=
  let code := recordFormula.rename (extend 0 (extend 6 (extend 3 (binaryVars 7 8))))
  let tail := finiteSequenceFormula.rename (binaryVars 3 10)
  ((consAt 5 4 3).and (tail.and ((relAt 8 4 1).and
    ((orderedPairAt 1 9 2).and ((Formula.member 0 2).and code))))).exists_.exists_.exists_.exists_.exists_

theorem realize_reads (hz : ZFModel E) (c a R T t V : M) :
    Realize E readsFormula (extend c (extend a (extend R (extend T (extend t (extend V Fin.elim0)))))) ↔
      Reads hz R T t V c a := by
  simp only [readsFormula,Reads,realize_exists,realize_and,realize_consAt,
    realize_finiteSequenceFormula,realize_orderedPairAt,realize_relAt,Realize,realize_rename]
  have ev (z b H label r : M) :
      (fun i => extend r (extend label (extend H (extend b
        (extend z (extend c (extend a (extend R (extend T (extend t (extend V Fin.elim0))))))))))
        (extend 0 (extend 6 (extend 3 (binaryVars 7 8))) i)) =
      extend r (extend a (extend b (extend R (extend T Fin.elim0)))) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    refine Fin.cases rfl (fun m => ?_) l
    exact Fin.cases rfl (fun w => Fin.elim0 w) m
  simp only [ev,realize_recordFormula hz]
  rfl

def readsAt {k} (c a R T t V : Fin k) : Formula k :=
  readsFormula.rename (extend c (extend a (extend R (extend T (binaryVars t V)))))

theorem realize_readsAt (hz : ZFModel E) {k} (c a R T t V : Fin k) (e : Fin k → M) :
    Realize E (readsAt c a R T t V) e ↔ Reads hz (e R) (e T) (e t) (e V) (e c) (e a) := by
  rw [readsAt,realize_rename]
  have ev : (fun i => e (extend c (extend a (extend R (extend T (binaryVars t V)))) i)) =
      extend (e c) (extend (e a) (extend (e R) (extend (e T) (extend (e t) (extend (e V) Fin.elim0))))) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    refine Fin.cases rfl (fun m => ?_) l
    refine Fin.cases rfl (fun n => ?_) m
    exact Fin.cases rfl (fun w => Fin.elim0 w) n
  rw [ev,realize_reads hz]

def Decodes (hz : ZFModel E) (R T t V X c Z : M) : Prop :=
  ∀ a, E a Z ↔ E a X ∧ Reads hz R T t V c a

def decodeFormula : Formula 7 :=
  .all ((Formula.member 0 2).iff ((Formula.member 0 3).and (readsAt 1 0 4 5 6 7)))

theorem realize_decode (hz : ZFModel E) (c Z X R T t V : M) :
    Realize E decodeFormula
      (extend c (extend Z (extend X (extend R (extend T (extend t (extend V Fin.elim0))))))) ↔
      Decodes hz R T t V X c Z := by
  simp only [decodeFormula,Decodes,Realize,realize_and,realize_iff,realize_readsAt hz]
  rfl

theorem exists_decoder (hz : ZFModel E) (R T t V X Y : M) :
    ∃ f, IsFunction E f Y (power hz X) ∧
      ∀ c Z, Rel E f c Z ↔ E c Y ∧ Decodes hz R T t V X c Z := by
  let params : Fin 5 → M := extend X (extend R (extend T (extend t (extend V Fin.elim0))))
  let f := graph hz decodeFormula params Y (power hz X)
  have f_spec (c Z : M) : Rel E f c Z ↔ E c Y ∧ E Z (power hz X) ∧ Decodes hz R T t V X c Z := by
    rw [rel_graph hz,realize_decode hz]
  have hf := graph_function hz decodeFormula params Y (power hz X) (by
    intro c Z Z' hc hZ hZ' hz₁ hz₂
    exact hz.extensionality Z Z' (fun a =>
      (((realize_decode hz c Z X R T t V).mp hz₁) a).trans
        (((realize_decode hz c Z' X R T t V).mp hz₂) a).symm)) (by
    intro c hc
    obtain ⟨Z,hZ⟩ := hz.separation 5 (readsAt 1 0 2 3 4 5)
      (extend c (extend R (extend T (extend t (extend V Fin.elim0))))) X
    have hdec : Decodes hz R T t V X c Z := fun a =>
      (hZ a).trans (and_congr_right (fun _ => realize_readsAt hz 1 0 2 3 4 5 _))
    exact ⟨Z,(mem_power hz Z X).mpr (fun a ha => ((hdec a).mp ha).1),
      (realize_decode hz _ _ _ _ _ _ _).mpr hdec⟩)
  refine ⟨f,hf,fun c Z => ?_⟩
  rw [f_spec c Z]
  exact ⟨fun ⟨hc,_,h⟩ => ⟨hc,h⟩,
    fun ⟨hc,h⟩ => ⟨hc,(mem_power hz Z X).mpr (fun a ha => ((h a).mp ha).1),h⟩⟩

theorem reads_at_cons (hz : ZFModel E) {R T t V c a z b H : M}
    (hT : IsFunctional E T) (hb : IsFiniteSequence E b V) (hcons : Cons E c z b)
    (hcol : Rel E T z (orderedPair hz t H)) :
    Reads hz R T t V c a ↔ ∃ r, E r H ∧ Record hz R T a b r := by
  constructor
  · rintro ⟨z',b',H',label,r,hcons',hb',hcol',hp,hr,hrec⟩
    have ez := cons_head_unique hz hcons' hcons
    subst z'
    have el := hT z label (orderedPair hz t H) hcol' hcol
    subst label
    have eH := ((orderedPair_eq_iff hz t H t H').mp ((isOrderedPair_iff hz _ _ _).mp hp)).2
    subst H'
    obtain ⟨n,hn,hb⟩ := (finiteSequence_iff hz b V).mp hb
    obtain ⟨m,hm,hb'⟩ := (finiteSequence_iff hz b' V).mp hb'
    have eb := tail_unique hz (tail_of_cons hz (natural_isOrdinal hz hn) hb.1.1 hcons)
      (tail_of_cons hz (natural_isOrdinal hz hm) hb'.1.1 hcons')
    exact ⟨r,hr,eb.symm ▸ hrec⟩
  · rintro ⟨r,hr,hrec⟩
    exact ⟨z,b,H,orderedPair hz t H,r,hcons,hb,hcol,(isOrderedPair_iff hz _ _ _).mpr rfl,hr,hrec⟩

end Boffa.InternalGraphDecoder
