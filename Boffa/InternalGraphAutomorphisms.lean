import Boffa.InternalMatchSyntax
import Boffa.InternalStagedGraph
import Boffa.InternalChoiceRecursion
import Boffa.InternalHistoryInvariant
import Boffa.InternalDisplacement

/-! Internal back-and-forth for the staged ground graph. The recursion and
the union of its values are sets of the ground model. -/
namespace Boffa.InternalStageMatching

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalVertexStage
  InternalFiniteSets InternalFunctionRestrictions InternalUnboundedFunctions
  InternalCompatibleUnions InternalChoiceRecursion InternalHistoryInvariant InternalWellOrdering InternalChoice InternalColors InternalOmegaSquared

universe u
variable {M : Type u} {E : M → M → Prop} {hz : ZFModel E}
variable {I C H f A B p m n : M}

theorem extend_both (K : GraphContext hz I C H f) (hc : Choice E)
    (hp : BoundedMatch E I A B p m)
    (hA : Enumerated E (omega hz) A) (hB : Enumerated E (omega hz) B)
    (hm : E m (omega hz)) (hn : E n (omega hz))
    (hs : SourceCover E I p n) (ht : TargetCover E I p n) :
    ∃ q b, E b (omega hz) ∧ BoundedMatch E I A B q b ∧ Subset E p q ∧
      SourceCover E I q (succ hz n) ∧ TargetCover E I q (succ hz n) := by
  obtain ⟨t,b,hb,hmatch,hpt,hts⟩ := extend_source K hc hp hA hm hn hs
  have hinv := inverse_match hz hmatch
  have hcover : SourceCover E I (inverse hz t I I) n := by
    intro y hy hyn
    obtain ⟨x,hxy⟩ := ht y hy hyn
    exact ⟨x,(inverse_rel hz hmatch.typed y x).mpr (rel_of_subset hpt x y hxy)⟩
  obtain ⟨v,c,hc',hv,htv,hvs⟩ := extend_source K hc hinv hB hb hn hcover
  have hq := inverse_match hz hv
  have htq : Subset E t (inverse hz v I I) := by
    apply subset_of_rel hz hmatch.typed
    intro x y hxy
    exact (inverse_rel hz hv.typed x y).mpr
      (rel_of_subset htv y x ((inverse_rel hz hmatch.typed y x).mpr hxy))
  refine ⟨_,c,hc',hq,fun z hz' => htq z (hpt z hz'),?_,?_⟩
  · intro x hx hxn
    obtain ⟨y,hxy⟩ := hts x hx hxn
    exact ⟨y,rel_of_subset htq x y hxy⟩
  · intro y hy hyn
    obtain ⟨x,hyx⟩ := hvs y hy hyn
    exact ⟨x,(inverse_rel hz hv.typed x y).mpr hyx⟩

def Admissible (E : M → M → Prop) (I A B w p i g y : M) : Prop :=
  (∃ b, E b w ∧ BoundedMatch E I A B y b) ∧
  SourceCover E I y i ∧ TargetCover E I y i ∧ Subset E p y ∧
  ∀ j q, E j i → Rel E g j q → Subset E q y

def admissibleAt {k} (I A B w p i g y : Fin k) : Formula k :=
  ((Formula.member 0 w.succ).and (matchAt y.succ I.succ A.succ B.succ 0)).exists_.and
  ((sourceCoverAt y I i).and ((targetCoverAt y I i).and ((subsetAt p y).and
    (.all (.all ((Formula.member 1 i.succ.succ).implies
      ((relAt g.succ.succ 1 0).implies (subsetAt 0 y.succ.succ))))))))

theorem realize_admissibleAt {k} (I A B w p i g y : Fin k) (e : Fin k → M) :
    Realize E (admissibleAt I A B w p i g y) e ↔
      Admissible E (e I) (e A) (e B) (e w) (e p) (e i) (e g) (e y) := by
  simp only [admissibleAt,realize_and,realize_exists,realize_matchAt,realize_sourceCoverAt,
    realize_targetCoverAt,realize_subsetAt,Realize,realize_relAt,Admissible]
  rfl

/-- Slots `[i,g,y,I,A,B,w,p]`. Use p as the default on histories that
have no admissible continuation. -/
def matchStepFormula : Formula 8 :=
  (admissibleAt 3 4 5 6 7 0 1 2).or
    (((admissibleAt 4 5 6 7 8 1 2 0).exists_).neg.and (Formula.equal 2 7))

theorem realize_matchStep (e : Fin 8 → M) :
    Realize E matchStepFormula e ↔
      Admissible E (e 3) (e 4) (e 5) (e 6) (e 7) (e 0) (e 1) (e 2) ∨
      (¬ ∃ y, Admissible E (e 3) (e 4) (e 5) (e 6) (e 7) (e 0) (e 1) y) ∧ e 2 = e 7 := by
  simp only [matchStepFormula,realize_or,realize_and,realize_neg,realize_exists,
    realize_admissibleAt,Realize]
  rfl

/-- Slots `[i,F,I,A,B,w,p]`. -/
def matchInvariantFormula : Formula 7 :=
  .all ((relAt 2 1 0).implies (admissibleAt 3 4 5 6 7 1 2 0))

theorem realize_matchInvariant (e : Fin 7 → M) :
    Realize E matchInvariantFormula e ↔
      ∀ y, Rel E (e 1) (e 0) y →
        Admissible E (e 2) (e 3) (e 4) (e 5) (e 6) (e 0) (e 1) y := by
  simp only [matchInvariantFormula,Realize,realize_relAt,realize_admissibleAt]
  rfl

theorem admissible_restrict (hz : ZFModel E) (I A B w p i F y : M) :
    Admissible E I A B w p i (restrict hz F i) y ↔ Admissible E I A B w p i F y := by
  constructor
  · rintro ⟨hb,hs,ht,hp,hist⟩
    exact ⟨hb,hs,ht,hp,fun j q hj hq => hist j q hj ((rel_restrict hz F i j q).mpr ⟨hq,hj⟩)⟩
  · rintro ⟨hb,hs,ht,hp,hist⟩
    exact ⟨hb,hs,ht,hp,fun j q hj hq => hist j q hj ((rel_restrict hz F i j q).mp hq).1⟩

theorem match_mem_power (hz : ZFModel E) {q : M} (hq : IsRelation E q I I) :
    E q (power hz (product hz I I)) := by
  apply (mem_power hz _ _).mpr
  intro z hz'
  obtain ⟨x,hx,y,hy,hpair⟩ := hq z hz'
  exact (mem_product hz z I I).mpr ⟨x,hx,y,hy,(isOrderedPair_iff hz z x y).mp hpair⟩

theorem exists_match_history (K : GraphContext hz I C H f) (hc : Choice E)
    (hp : BoundedMatch E I A B p m) (hm : E m (omega hz))
    (hA : Enumerated E (omega hz) A) (hB : Enumerated E (omega hz) B) :
    ∃ F, IsFunction E F (omega hz) (power hz (product hz I I)) ∧
      ∀ i y, E i (omega hz) → Rel E F i y → Admissible E I A B (omega hz) p i F y := by
  classical
  let w := omega hz
  let params : Fin 5 → M := extend I (extend A (extend B (extend w (extend p Fin.elim0))))
  obtain ⟨F,hF,hrec⟩ := exists_bounded_choice_recursion hz hc (omega_isOrdinal hz)
    matchStepFormula params (power hz (product hz I I)) (by
      intro i hi g hg
      by_cases hx : ∃ y, Admissible E I A B w p i g y
      · obtain ⟨y,hy⟩ := hx
        obtain ⟨b,hb,hmatch⟩ := hy.1
        exact ⟨y,match_mem_power hz hmatch.typed,(realize_matchStep _).mpr (Or.inl hy)⟩
      · exact ⟨p,match_mem_power hz hp.typed,(realize_matchStep _).mpr (Or.inr ⟨hx,rfl⟩)⟩)
  refine ⟨F,hF,?_⟩
  have step (i : M) (hi : E i w) (y : M) (hy : Rel E F i y)
      (hex : ∃ q, Admissible E I A B w p i F q) : Admissible E I A B w p i F y := by
    apply (admissible_restrict hz I A B w p i F y).mp
    rcases (realize_matchStep _).mp (hrec i y hi hy) with h | h
    · exact h
    · obtain ⟨q,hq⟩ := hex
      exact False.elim (h.1 ⟨q,(admissible_restrict hz I A B w p i F q).mpr hq⟩)
  let env := extend F params
  have inv : ∀ i, E i w → Realize E matchInvariantFormula (extend i env) := by
    apply omega_induction hz matchInvariantFormula env
    · apply (realize_matchInvariant _).mpr
      intro y hy
      apply step (empty hz) (empty_mem_omega hz) y hy
      refine ⟨p,⟨m,hm,hp⟩,?_,?_,fun _ h => h,?_⟩
      · rintro x hx ⟨j,hj,_⟩
        exact False.elim (mem_empty hz j hj)
      · rintro x hx ⟨j,hj,_⟩
        exact False.elim (mem_empty hz j hj)
      · exact fun j _ hj => False.elim (mem_empty hz j hj)
    · intro i hi hprev
      apply (realize_matchInvariant _).mpr
      intro y hy
      obtain ⟨q,hq⟩ := hF.2 i hi
      obtain ⟨⟨b,hb,hmatch⟩,hsrc,htgt,hpq,hist⟩ := (realize_matchInvariant _).mp hprev q hq
      obtain ⟨v,c,hc',hv,hqv,hsrc',htgt'⟩ := extend_both K hc hmatch hA hB hb hi hsrc htgt
      apply step (succ hz i) (succ_mem_omega hz hi) y hy
      refine ⟨v,⟨c,hc',hv⟩,hsrc',htgt',fun z hz' => hqv z (hpq z hz'),?_⟩
      intro j r hj hr
      rcases (mem_succ hz j i).mp hj with hj | rfl
      · exact fun z hz' => hqv z (hist j r hj hr z hz')
      · rw [hF.1.2 _ r q hr hq]
        exact hqv
  exact fun i y hi hy => (realize_matchInvariant _).mp (inv i hi) y hy


theorem exists_automorphism_of_bounded_match (K : GraphContext hz I C H f) (hc : Choice E)
    (hp : BoundedMatch E I A B p m) (hm : E m (omega hz))
    (hA : Enumerated E (omega hz) A) (hB : Enumerated E (omega hz) B) :
    ∃ g, InternalDisplacement.Automorphism E I (edgeGraph hz I) (colorGraph hz I C) g ∧
      Subset E p g := by
  obtain ⟨F,hF,hist⟩ := exists_match_history K hc hp hm hA hB
  let S := fullRange hz (functionOn_of_function hF)
  let g := union hz S
  have hS (q : M) : E q S ↔ ∃ i, Rel E F i q :=
    isRange_fullRange hz (functionOn_of_function hF) q
  have valid (i q : M) (hr : Rel E F i q) : Admissible E I A B (omega hz) p i F q :=
    hist i q (rel_typed hz hF.1.1 hr).1 hr
  have part (i q : M) (hr : Rel E F i q) : PartialIso E I q := by
    obtain ⟨b,_,hb⟩ := (valid i q hr).1
    exact hb.toPartialIso
  have hin (i q : M) (hr : Rel E F i q) : Subset E q g :=
    member_subset_union hz ((hS q).mpr ⟨i,hr⟩)
  have typed : IsRelation E g I I :=
    union_relation hz (fun q hq => by
      obtain ⟨i,hi⟩ := (hS q).mp hq
      exact (part i q hi).typed)
  have merge (x y u v : M) (hxy : Rel E g x y) (huv : Rel E g u v) :
      ∃ q, PartialIso E I q ∧ Rel E q x y ∧ Rel E q u v := by
    obtain ⟨q,hq,hxy'⟩ := (rel_union hz S x y).mp hxy
    obtain ⟨r,hr,huv'⟩ := (rel_union hz S u v).mp huv
    obtain ⟨i,hi⟩ := (hS q).mp hq
    obtain ⟨j,hj⟩ := (hS r).mp hr
    have hi' := (rel_typed hz hF.1.1 hi).1
    have hj' := (rel_typed hz hF.1.1 hj).1
    rcases ordinal_trichotomy hz (natural_isOrdinal hz hi') (natural_isOrdinal hz hj')
      with hij | rfl | hji
    · exact ⟨r,part j r hj,rel_of_subset ((valid j r hj).2.2.2.2 i q hij hi) x y hxy',huv'⟩
    · rw [hF.1.2 i q r hi hj] at hxy'
      exact ⟨r,part i r hj,hxy',huv'⟩
    · exact ⟨q,part i q hi,hxy',rel_of_subset ((valid i q hi).2.2.2.2 j r hji hj) u v huv'⟩
  have functional : IsFunctional E g := by
    intro x y z hy hz'
    obtain ⟨q,hq,hy',hz''⟩ := merge x y x z hy hz'
    exact hq.functional x y z hy' hz''
  have injective : ∀ x y z, Rel E g x z → Rel E g y z → x = y := by
    intro x y z hx hy
    obtain ⟨q,hq,hx',hy'⟩ := merge x z y z hx hy
    exact hq.injective x y z hx' hy'
  have cover (x : M) (hx : E x I) : ∃ i, E i (omega hz) ∧ Below E x i := by
    obtain ⟨a,_,_,b,T,k,_,_,_,hv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hx
    have ha : StageOf E x a := ⟨b,T,k,hv⟩
    exact ⟨succ hz a,succ_mem_omega hz (stage_in_omega K hx ha),
      a,(mem_succ hz a a).mpr (Or.inr rfl),ha⟩
  have total : ∀ x, E x I → Dom E g x := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := cover x hx
    obtain ⟨q,hq⟩ := hF.2 i hi
    obtain ⟨y,hy⟩ := (valid i q hq).2.1 x hx hxi
    exact ⟨y,rel_of_subset (hin i q hq) x y hy⟩
  have onto : ∀ y, E y I → Ran E g y := by
    intro y hy
    obtain ⟨i,hi,hyi⟩ := cover y hy
    obtain ⟨q,hq⟩ := hF.2 i hi
    obtain ⟨x,hx⟩ := (valid i q hq).2.2.1 y hy hyi
    exact ⟨x,rel_of_subset (hin i q hq) x y hx⟩
  have bij : IsBijection E g I I := ⟨⟨⟨⟨typed,functional⟩,total⟩,injective⟩,onto⟩
  refine ⟨g,⟨bij,?_,?_⟩,?_⟩
  · intro x y a d hxa hyd
    obtain ⟨q,hq,ha',hd'⟩ := merge x a y d hxa hyd
    obtain ⟨hx,ha⟩ := rel_typed hz typed hxa
    obtain ⟨hy,hd⟩ := rel_typed hz typed hyd
    rw [rel_edgeGraph,rel_edgeGraph]
    simpa only [hx,hy,ha,hd,true_and] using! (hq.edges x a y d ha' hd').symm
  · intro x y b hxy
    obtain ⟨q,hq,hxy'⟩ := (rel_union hz S x y).mp hxy
    obtain ⟨i,hi⟩ := (hS q).mp hq
    obtain ⟨hx,hy⟩ := rel_typed hz typed hxy
    rw [rel_colorGraph,rel_colorGraph]
    simp only [hx,hy,true_and,(part i q hi).colors x y b hxy']
  · obtain ⟨q,hq⟩ := hF.2 (empty hz) (empty_mem_omega hz)
    exact fun z hz' => hin _ _ hq z ((valid _ _ hq).2.2.2.1 z hz')

/-- Slots `[i,e,w]`. The values of e on i all have stage below one b in w. -/
def stageBoundFormula : Formula 3 :=
  ((Formula.member 0 3).and
    (.all (.all ((Formula.member 1 3).implies ((relAt 4 1 0).implies (belowAt 0 2)))))).exists_

theorem realize_stageBound (env : Fin 3 → M) :
    Realize E stageBoundFormula env ↔
      ∃ b, E b (env 2) ∧ ∀ j x, E j (env 0) → Rel E (env 1) j x → Below E x b := by
  simp only [stageBoundFormula,realize_exists,realize_and,Realize,realize_relAt,realize_belowAt]
  rfl

theorem enumerated_bounded (K : GraphContext hz I C H f)
    (hA : Enumerated E (omega hz) A) (hsub : Subset E A I) :
    ∃ b, E b (omega hz) ∧ ∀ x, E x A → Below E x b := by
  obtain ⟨a,e,ha,he,hAr⟩ := hA
  let env : Fin 2 → M := extend e (extend (omega hz) Fin.elim0)
  have bounds : ∀ i, E i (omega hz) → Realize E stageBoundFormula (extend i env) := by
    apply omega_induction hz stageBoundFormula env
    · exact (realize_stageBound _).mpr
        ⟨empty hz,empty_mem_omega hz,fun j _ hj => False.elim (mem_empty hz j hj)⟩
    · intro i hi hprev
      obtain ⟨b,hb,hbound⟩ := (realize_stageBound _).mp hprev
      apply (realize_stageBound _).mpr
      by_cases hstep : ∃ x, Rel E e i x
      · obtain ⟨y,hy⟩ := hstep
        have hyI := hsub y (rel_typed hz he.1.1 hy).2
        obtain ⟨s,_,_,c,T,k,_,_,_,hv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hyI
        have hv' : StageOf E y s := ⟨c,T,k,hv⟩
        obtain ⟨r,hr,hbr,hsr⟩ := fresh_stage hz hb (stage_in_omega K hyI hv')
        refine ⟨r,hr,?_⟩
        intro j x hj hx
        rcases (mem_succ hz j i).mp hj with hj | rfl
        · exact below_mono (natural_isOrdinal hz hr) hbr (hbound j x hj hx)
        · rw [he.1.2 _ x y hx hy]
          exact ⟨s,hsr,hv'⟩
      · refine ⟨b,hb,?_⟩
        intro j x hj hx
        rcases (mem_succ hz j i).mp hj with hj | rfl
        · exact hbound j x hj hx
        · exact False.elim (hstep ⟨x,hx⟩)
  obtain ⟨b,hb,hbound⟩ := (realize_stageBound _).mp (bounds a ha)
  refine ⟨b,hb,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := (hAr x).mp hx
  exact hbound j x (rel_typed hz he.1.1 hj).1 hj

theorem exists_automorphism_of_finite_match (K : GraphContext hz I C H f) (hc : Choice E)
    (hp : PartialIso E I p) (hpAB : IsBijection E p A B)
    (hA : Enumerated E (omega hz) A) (hB : Enumerated E (omega hz) B) :
    ∃ g, InternalDisplacement.Automorphism E I (edgeGraph hz I) (colorGraph hz I C) g ∧
      Subset E p g := by
  have hA' : Subset E A I := by
    intro x hx
    obtain ⟨y,hy⟩ := hpAB.1.1.2 x hx
    exact (rel_typed hz hp.typed hy).1
  have hB' : Subset E B I := by
    intro y hy
    obtain ⟨x,hx⟩ := hpAB.2 y hy
    exact (rel_typed hz hp.typed hx).2
  obtain ⟨a,ha,hba⟩ := enumerated_bounded K hA hA'
  obtain ⟨b,hb,hbb⟩ := enumerated_bounded K hB hB'
  obtain ⟨m,hm,ham,hbm⟩ := fresh_stage hz ha hb
  have hm' := natural_isOrdinal hz hm
  have typed := hpAB.1.1.1.1
  have match' : BoundedMatch E I A B p m := by
    refine ⟨hp,?_,hpAB.1.1.2,hpAB.2,?_,?_⟩
    · intro x y hxy
      have h := rel_typed hz typed hxy
      exact ⟨below_mono hm' ham (hba x h.1),below_mono hm' hbm (hbb y h.2)⟩
    · exact fun x y hxy hx => False.elim (hx (rel_typed hz typed hxy).1)
    · exact fun x y hxy hy => False.elim (hy (rel_typed hz typed hxy).2)
  exact exists_automorphism_of_bounded_match K hc match' hm hA hB

/-- Every actual internally finite partial isomorphism extends to an
actual automorphism of the parameter-free ground graph. -/
theorem graphData_homogeneous (hz : ZFModel E) (hc : Choice E)
    {I R T C p A B : M} (data : GraphData E I R T C)
    (hp : PartialIso E I p) (hpAB : IsBijection E p A B)
    (hA : Enumerated E (omega hz) A) (hB : Enumerated E (omega hz) B) :
    ∃ g, InternalDisplacement.Automorphism E I R T g ∧ Subset E p g := by
  obtain ⟨w,H,f,hw,_,hH,hrec,hI,hR,hT⟩ := data
  have hw' := (omegaSet_iff_eq hz w).mp hw
  have hH' : H = compatibility hz C := (graphOf_eq hz _ _ _ _).mp hH
  have hR' : R = edgeGraph hz I := (graphOf_eq hz _ _ _ _).mp hR
  have hT' : T = colorGraph hz I C := (graphOf_eq hz _ _ _ _).mp hT
  subst w H R T
  have K : GraphContext hz I C (compatibility hz C) f :=
    ⟨hrec.1,stages_witness hz hrec,hI,compatibility_symmetric hz C⟩
  exact exists_automorphism_of_finite_match K hc hp hpAB hA hB

end Boffa.InternalStageMatching
