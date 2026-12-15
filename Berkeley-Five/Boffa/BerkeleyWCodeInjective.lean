import Boffa.BerkeleyWCodeRules

/-! The empty tuple reads the length, tag zero reads a bit of H,
and tag i+1 reads exactly the neighborhood of the i-th entry. -/
namespace Berkeley.WCode

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalGraphRecords
  InternalFiniteOrbits InternalRankedRecords InternalCumulativeHierarchy
  InternalFiniteSequences InternalTupleTransport InternalFunctionUpdates
  InternalDisplacement InternalSequenceOrder SequenceCompactness

variable {W : Type} {E : W → W → Prop} (hz : ZFModel E)

theorem dom {a n U : W} (ha : IsFunction E a n U) (hz : ZFModel E) : IsDomain E n a :=
  fun i => ⟨ha.2 i,fun ⟨_,h⟩ => (rel_typed hz ha.1.1 h).1⟩

noncomputable def oneTuple (x : W) : W := update hz (empty hz) (empty hz) x

theorem read_one (x y : W) : Rel E (oneTuple hz x) (empty hz) y ↔ y = x := by
  rw [oneTuple,rel_update,or_iff_right (not_rel_empty hz _ _),and_iff_right rfl]

theorem one_is_tuple {U x : W} (hx : E x U) :
    IsFunction E (oneTuple hz x) (succ hz (empty hz)) U := by
  refine ⟨partialFunction_update hz (isPartialFunction_empty hz _ _)
    ((mem_succ hz _ _).mpr (Or.inr rfl)) hx (fun ⟨y,h⟩ => not_rel_empty hz _ y h),?_⟩
  intro i hi
  rcases (mem_succ hz i _).mp hi with hi|rfl
  · exact False.elim (mem_empty hz i hi)
  · exact ⟨x,(read_one hz _ _).mpr rfl⟩

theorem zero_ne_succ (i : W) : empty hz ≠ succ hz i :=
  fun e => mem_empty hz i (e.symm ▸ (mem_succ hz i i).mpr (Or.inr rfl))

theorem read_length (R T s H b B : W) :
    Mark hz R T s H b B (empty hz) ↔ IsDomain E B b := by
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩)
    · exact h
    · exact False.elim (zero_ne_succ hz _ (domain_unique hz (isDomain_empty hz) h))
  · exact fun h => Or.inl ⟨h,isDomain_empty hz⟩

theorem mark_one (R T s H b B : W) {U x : W} (hx : E x U) :
    Mark hz R T s H b B (oneTuple hz x) ↔
      (B = empty hz ∧ ∃ d, E d H ∧ Rel E T x (orderedPair hz s d)) ∨
      (∃ i, B = succ hz i ∧ ∃ z, Rel E b i z ∧ Rel E R x z) := by
  have hd := dom (one_is_tuple hz hx) hz
  have hno : ¬ IsDomain E (empty hz) (oneTuple hz x) :=
    fun h => zero_ne_succ hz _ (domain_unique hz h hd)
  simp only [Mark,hno,and_false,false_or,hd,true_and,ColorSample,EdgeSample,read_one,exists_eq_left]
  constructor
  · rintro (h|⟨i,hi,y,z,rfl,hz',he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,hi,z,hz',he⟩
  · rintro (h|⟨i,hi,z,hz',he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,hi,x,z,rfl,hz',he⟩

theorem read_color (R s H b : W) {U x T d : W} (hx : E x U)
    (hT : IsFunctional E T) (hcol : Rel E T x (orderedPair hz s d)) :
    Mark hz R T s H b (empty hz) (oneTuple hz x) ↔ E d H := by
  rw [mark_one hz _ _ _ _ _ _ hx]
  constructor
  · rintro (⟨_,e,he,h⟩|⟨i,h,_⟩)
    · have hde := ((orderedPair_eq_iff hz _ _ _ _).mp (hT _ _ _ h hcol)).2
      exact hde ▸ he
    · exact False.elim (zero_ne_succ hz _ h)
  · exact fun h => Or.inl ⟨rfl,d,h,hcol⟩

theorem read_edge (R T s H : W) {U x b i z : W} (hx : E x U)
    (hi : E i (omega hz)) (hb : IsFunctional E b) (hz' : Rel E b i z) :
    Mark hz R T s H b (succ hz i) (oneTuple hz x) ↔ Rel E R x z := by
  rw [mark_one hz _ _ _ _ _ _ hx]
  constructor
  · rintro (⟨he,_⟩|⟨j,he,y,hy,h⟩)
    · exact False.elim (zero_ne_succ hz _ he.symm)
    · obtain rfl := InternalInfiniteCardinals.ordinal_succ_injective hz (natural_isOrdinal hz hi) he
      exact (hb _ _ _ hy hz') ▸ h
  · exact fun h => Or.inr ⟨i,rfl,z,hz',h⟩

theorem separates {V U V' U' R T s : W} (hV : Subset E (omega hz) V)
    (hT : IsFunctional E T)
    (hcolors : ∀ d, E d V' → ∃ x, E x U ∧ Rel E T x (orderedPair hz s d))
    (hdist : ∀ y z, E y U' → E z U' → ∃ x, E x U ∧ Rel E R x y ∧ (z ≠ y → ¬ Rel E R x z))
    (y z : W) (hy : E y (space hz V' U')) (hz' : E z (space hz V' U'))
    (same : ∀ x, E x (space hz V U) →
      (Rel E (encoder hz R T s (space hz V U) (space hz V' U')) y x ↔
       Rel E (encoder hz R T s (space hz V U) (space hz V' U')) z x)) : y = z := by
  obtain ⟨H,b,rfl,hH,hb⟩ := (mem_space hz _ _ _).mp hy
  obtain ⟨H',b',rfl,hH',hb'⟩ := (mem_space hz _ _ _).mp hz'
  obtain ⟨n,hn,hb⟩ := (finiteSequence_iff hz _ _).mp hb
  obtain ⟨m,hm,hb'⟩ := (finiteSequence_iff hz _ _).mp hb'
  have eq {B a : W} (hB : E B (omega hz)) (ha : IsFiniteSequence E a U) :
      Mark hz R T s H b B a ↔ Mark hz R T s H' b' B a := by
    have hx := (pair_mem hz V U B a).mpr ⟨fun i hi => hV _ (omega_transitive hz B hB i hi),ha⟩
    rw [← rel_encode hz _ _ _ hy hx,← rel_encode hz _ _ _ hz' hx]
    exact same _ hx
  have length := eq hn ((finiteSequence_iff hz _ U).mpr
    ⟨empty hz,empty_mem_omega hz,isFunction_empty hz U⟩)
  rw [read_length,read_length] at length
  have hnm := domain_unique hz (length.mp (dom hb hz)) (dom hb' hz)
  subst m
  have one {x : W} (hx : E x U) : IsFiniteSequence E (oneTuple hz x) U :=
    (finiteSequence_iff hz _ _).mpr ⟨_,succ_mem_omega hz (empty_mem_omega hz),one_is_tuple hz hx⟩
  have sameH (d : W) (hd : E d V') : E d H ↔ E d H' := by
    obtain ⟨x,hx,hc⟩ := hcolors d hd
    rw [← read_color hz R s _ b hx hT hc,← read_color hz R s _ b' hx hT hc]
    exact eq (empty_mem_omega hz) (one hx)
  have heH := hz.extensionality H H' (fun d =>
    ⟨fun h => (sameH d (hH d h)).mp h,fun h => (sameH d (hH' d h)).mpr h⟩)
  have val (i y z : W) (hy : Rel E b i y) (hz' : Rel E b' i z) : y = z := by
    obtain ⟨hi,hyU⟩ := rel_typed hz hb.1.1 hy
    have hiω := omega_transitive hz n hn i hi
    obtain ⟨x,hx,he,hne⟩ := hdist y z hyU (rel_typed hz hb'.1.1 hz').2
    have edge := eq (succ_mem_omega hz hiω) (one hx)
    rw [read_edge hz _ _ _ _ hx hiω hb.1.2 hy,read_edge hz _ _ _ _ hx hiω hb'.1.2 hz'] at edge
    exact (Classical.byContradiction fun h => hne h (edge.mp he) : z = y).symm
  have heb : b = b' := by
    apply graph_ext hz hb.1.1 hb'.1.1
    intro i y
    constructor
    · intro h
      obtain ⟨z,hz'⟩ := hb'.2 i (rel_typed hz hb.1.1 h).1
      exact (val i y z h hz').symm ▸ hz'
    · intro h
      obtain ⟨z,hz'⟩ := hb.2 i (rel_typed hz hb'.1.1 h).1
      exact (val i z y hz' h) ▸ hz'
  rw [heH,heb]

end Berkeley.WCode
