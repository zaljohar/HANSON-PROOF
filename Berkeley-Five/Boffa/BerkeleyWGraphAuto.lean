import Boffa.BerkeleyWGraphPlace

/-! Lemma 4(ii). A first-order, single-valued operation extends a partial
isomorphism in both directions. The recurrence and union of the history
are internal, even when the model has nonstandard natural numbers. -/
namespace Berkeley.WGraph
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOmega InternalOrdinals InternalWellOrdering
  InternalStageMatching InternalVertexStage InternalFiniteSets InternalInfiniteCardinals
  InternalFunctionRestrictions InternalUnboundedFunctions InternalCompatibleUnions
  InternalHistoryInvariant InternalBoundedRecursion InternalSetNames

variable {M : Type} {E : M → M → Prop} {hz : ZFModel E}
variable {I C H f A B p m n r : M}

def expandedAt {k} (I w p n q : Fin k) : Formula k :=
  let v : Fin 5 → Fin (k+3) :=
    extend 1 (extend 0 (extend p.succ.succ.succ (extend n.succ.succ.succ (fun _ => 2))))
  ((freshAt w.succ p.succ 0).and ((relationAt q.succ I.succ I.succ).and
    (.all (.all (.iff (relAt q.succ.succ.succ 1 0)
      (.and (.member 1 I.succ.succ.succ)
        (.and (.member 0 I.succ.succ.succ) (extensionFormula.rename v)))))))).exists_

theorem expanded_spec {k} (I w p n q : Fin k) (e : Fin k → M) :
    Realize E (expandedAt I w p n q) e ↔ Expanded E (e I) (e w) (e p) (e n) (e q) := by
  simp only [expandedAt,Realize,realize_exists,realize_and,fresh_spec,realize_relationAt,
    realize_relAt,realize_iff,realize_rename,realize_extension,Expanded]
  rfl

def Flip (E : M → M → Prop) (I p q : M) : Prop :=
  IsRelation E q I I ∧ ∀ x y, Rel E q x y ↔ Rel E p y x

def flipAt {k} (I p q : Fin k) : Formula k :=
  (relationAt q I I).and
    (.all (.all (.iff (relAt q.succ.succ 1 0) (relAt p.succ.succ 0 1))))

theorem flip_spec {k} (I p q : Fin k) (e : Fin k → M) :
    Realize E (flipAt I p q) e ↔ Flip E (e I) (e p) (e q) := by
  simp only [flipAt,Realize,realize_and,realize_relationAt,realize_relAt,realize_iff,Flip]
  rfl

theorem flip_unique (hz : ZFModel E) {q u : M} (hq : Flip E I p q) (hu : Flip E I p u) : q = u :=
  graph_ext hz hq.1 hu.1 (fun x y => (hq.2 x y).trans (hu.2 x y).symm)

def Both (E : M → M → Prop) (I w p n q : M) : Prop :=
  ∃ t u v, Expanded E I w p n t ∧ Flip E I t u ∧ Expanded E I w u n v ∧ Flip E I v q

def bothAt {k} (I w p n q : Fin k) : Formula k :=
  let J := I.succ.succ.succ
  ((expandedAt J w.succ.succ.succ p.succ.succ.succ n.succ.succ.succ 2).and
    ((flipAt J 2 1).and ((expandedAt J w.succ.succ.succ 1 n.succ.succ.succ 0).and
      (flipAt J 0 q.succ.succ.succ)))).exists_.exists_.exists_

theorem both_spec {k} (I w p n q : Fin k) (e : Fin k → M) :
    Realize E (bothAt I w p n q) e ↔ Both E (e I) (e w) (e p) (e n) (e q) := by
  simp only [bothAt,realize_exists,realize_and,expanded_spec,flip_spec,Both]
  rfl

theorem both_unique {q s : M} (hq : Both E I (omega hz) p n q)
    (hs : Both E I (omega hz) p n s) : q = s := by
  obtain ⟨t,u,v,h₁,h₂,h₃,h₄⟩ := hq
  obtain ⟨t',u',v',h₁',h₂',h₃',h₄'⟩ := hs
  have e₁ := expanded_unique h₁ h₁'
  subst t'
  have e₂ := flip_unique hz h₂ h₂'
  subst u'
  have e₃ := expanded_unique h₃ h₃'
  subst v'
  exact flip_unique hz h₄ h₄'

theorem expand_both (K : GraphContext hz I C H f)
    (hp : BoundedMatch E I A B p m)
    (hA : Enumerated E (omega hz) A) (hB : Enumerated E (omega hz) B)
    (hm : E m (omega hz)) (hn : E n (omega hz))
    (hs : SourceCover E I p n) (ht : TargetCover E I p n) :
    ∃ q b, E b (omega hz) ∧ Both E I (omega hz) p n q ∧
      BoundedMatch E I A B q b ∧ Subset E p q ∧
      SourceCover E I q (succ hz n) ∧ TargetCover E I q (succ hz n) := by
  obtain ⟨t,b,hb,hfirst,hmatch,hpt,hts⟩ := expand_source K hp hA hm hn hs
  have hinv := inverse_match hz hmatch
  have hcover : SourceCover E I (inverse hz t I I) n := by
    intro y hy hyn
    obtain ⟨x,hxy⟩ := ht y hy hyn
    exact ⟨x,(inverse_rel hz hmatch.typed y x).mpr (rel_of_subset hpt x y hxy)⟩
  obtain ⟨v,c,hc',hsecond,hv,htv,hvs⟩ := expand_source K hinv hB hb hn hcover
  have hq := inverse_match hz hv
  have htq : Subset E t (inverse hz v I I) := by
    apply subset_of_rel hz hmatch.typed
    intro x y hxy
    exact (inverse_rel hz hv.typed x y).mpr
      (rel_of_subset htv y x ((inverse_rel hz hmatch.typed y x).mpr hxy))
  refine ⟨_,c,hc',⟨t,_,v,hfirst,⟨hinv.typed,inverse_rel hz hmatch.typed⟩,
    hsecond,⟨hq.typed,inverse_rel hz hv.typed⟩⟩,hq,fun z hz' => htq z (hpt z hz'),?_,?_⟩
  · intro x hx hxn
    obtain ⟨y,hxy⟩ := hts x hx hxn
    exact ⟨y,rel_of_subset htq x y hxy⟩
  · intro y hy hyn
    obtain ⟨x,hyx⟩ := hvs y hy hyn
    exact ⟨x,(inverse_rel hz hv.typed x y).mpr hyx⟩

def Next (E : M → M → Prop) (I w z p i g y : M) : Prop :=
  (i = z ∧ y = p) ∨
    ∃ j q, E j w ∧ IsSuccessor E i j ∧ Rel E g j q ∧ Both E I w q j y

def nextAt {k} (I w z p i g y : Fin k) : Formula k :=
  ((Formula.equal i z).and (.equal y p)).or
    (((Formula.member 1 w.succ.succ).and ((successorAt i.succ.succ 1).and
      ((relAt g.succ.succ 1 0).and (bothAt I.succ.succ w.succ.succ 0 1 y.succ.succ)))).exists_.exists_)

theorem next_spec {k} (I w z p i g y : Fin k) (e : Fin k → M) :
    Realize E (nextAt I w z p i g y) e ↔ Next E (e I) (e w) (e z) (e p) (e i) (e g) (e y) := by
  simp only [nextAt,realize_or,realize_and,realize_exists,Realize,
    realize_successorAt,realize_relAt,both_spec,Next]
  rfl

theorem next_unique {i g x y : M} (hg : IsFunctional E g)
    (hx : Next E I (omega hz) (empty hz) p i g x)
    (hy : Next E I (omega hz) (empty hz) p i g y) : x = y := by
  have hn (j : M) (h : IsSuccessor E (empty hz) j) : False := by
    apply mem_empty hz j
    rw [(isSuccessor_iff hz _ _).mp h]
    exact (mem_succ hz _ _).mpr (Or.inr rfl)
  rcases hx with ⟨he,hx⟩|⟨j,q,hj,hj',hq,hx⟩ <;>
    rcases hy with ⟨he',hy⟩|⟨k,t,hk,hk',ht,hy⟩
  · exact hx.trans hy.symm
  · exact (hn k (he ▸ hk')).elim
  · exact (hn j (he' ▸ hj')).elim
  · have ej := ordinal_succ_injective hz (natural_isOrdinal hz hj)
      (((isSuccessor_iff hz _ _).mp hj').symm.trans ((isSuccessor_iff hz _ _).mp hk'))
    subst k
    have eq := hg _ _ _ hq ht
    subst t
    exact both_unique hx hy

/-- On unrelated histories which lack a next step, default to p. -/
def totalStep : Formula 7 :=
  (nextAt 3 4 5 6 0 1 2).or
    ((nextAt 4 5 6 7 1 2 0).exists_.neg.and (.equal 2 6))

theorem total_spec (e : Fin 7 → M) :
    Realize E totalStep e ↔
      Next E (e 3) (e 4) (e 5) (e 6) (e 0) (e 1) (e 2) ∨
      (¬ ∃ y, Next E (e 3) (e 4) (e 5) (e 6) (e 0) (e 1) y) ∧ e 2 = e 6 := by
  simp only [totalStep,realize_or,realize_neg,realize_and,realize_exists,Realize,next_spec]
  rfl

theorem history (K : GraphContext hz I C H f)
    (hp : BoundedMatch E I A B p m) (hm : E m (omega hz))
    (hA : Enumerated E (omega hz) A) (hB : Enumerated E (omega hz) B) :
    ∃ F, IsFunction E F (omega hz) (power hz (product hz I I)) ∧
      ∀ i y, E i (omega hz) → Rel E F i y → Admissible E I A B (omega hz) p i F y := by
  classical
  let w := omega hz
  let v := extend I (extend w (extend (empty hz) (extend p Fin.elim0)))
  obtain ⟨F,hF,hrec⟩ := exists_bounded_recursion hz (omega_isOrdinal hz)
    totalStep v (power hz (product hz I I)) (by
      intro i hi g hg
      by_cases hx : ∃ y, Next E I w (empty hz) p i g y
      · obtain ⟨y,hy⟩ := hx
        have hrel : IsRelation E y I I := by
          rcases hy with ⟨_,he⟩|⟨_,_,_,_,_,_,_,_,_,_,_,ht,_⟩
          · exact he.symm ▸ hp.typed
          · exact ht
        refine ⟨y,⟨match_mem_power hz hrel,(total_spec _).mpr (Or.inl hy)⟩,?_⟩
        intro u hu
        rcases (total_spec _).mp hu.2 with h|h
        · exact next_unique hg.1.2 h hy
        · exact (h.1 ⟨y,hy⟩).elim
      · refine ⟨p,⟨match_mem_power hz hp.typed,(total_spec _).mpr (Or.inr ⟨hx,rfl⟩)⟩,?_⟩
        intro u hu
        rcases (total_spec _).mp hu.2 with h|h
        · exact (hx ⟨u,h⟩).elim
        · exact h.2)
  refine ⟨F,hF,?_⟩
  have step (i : M) (hi : E i w) (y : M) (hy : Rel E F i y) (q : M)
      (hq : Next E I w (empty hz) p i (restrict hz F i) q) : y = q := by
    rcases (total_spec _).mp (hrec i y hi hy) with h|h
    · apply next_unique _ h hq
      intro j x z hx hz'
      exact hF.1.2 _ _ _ ((rel_restrict hz _ _ _ _).mp hx).1 ((rel_restrict hz _ _ _ _).mp hz').1
    · exact (h.1 ⟨q,hq⟩).elim
  let params : Fin 5 → M := extend I (extend A (extend B (extend w (extend p Fin.elim0))))
  let env := extend F params
  have inv : ∀ i, E i w → Realize E matchInvariantFormula (extend i env) := by
    apply omega_induction hz matchInvariantFormula env
    · apply (realize_matchInvariant _).mpr
      intro y hy
      have he := step (empty hz) (empty_mem_omega hz) y hy p (Or.inl ⟨rfl,rfl⟩)
      subst y
      refine ⟨⟨m,hm,hp⟩,?_,?_,fun _ h => h,?_⟩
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
      obtain ⟨v,c,hc',hboth,hv,hqv,hsrc',htgt'⟩ := expand_both K hmatch hA hB hb hi hsrc htgt
      have he := step (succ hz i) (succ_mem_omega hz hi) y hy v
        (Or.inr ⟨i,q,hi,(isSuccessor_iff hz _ _).mpr rfl,
          (rel_restrict hz _ _ _ _).mpr ⟨hq,(mem_succ hz _ _).mpr (Or.inr rfl)⟩,hboth⟩)
      subst y
      refine ⟨⟨c,hc',hv⟩,hsrc',htgt',fun z hz' => hqv z (hpq z hz'),?_⟩
      intro j r hj hr
      rcases (mem_succ hz j i).mp hj with hj | rfl
      · exact fun z hz' => hqv z (hist j r hj hr z hz')
      · rw [hF.1.2 _ r q hr hq]
        exact hqv
  exact fun i y hi hy => (realize_matchInvariant _).mp (inv i hi) y hy

theorem bounded_auto (K : GraphContext hz I C H f)
    (hp : BoundedMatch E I A B p m) (hm : E m (omega hz))
    (hA : Enumerated E (omega hz) A) (hB : Enumerated E (omega hz) B) :
    ∃ g, InternalDisplacement.Automorphism E I (edgeGraph hz I) (colorGraph hz I C) g ∧
      Subset E p g := by
  obtain ⟨F,hF,hist⟩ := history K hp hm hA hB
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

theorem finite_auto (K : GraphContext hz I C H f)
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
  exact bounded_auto K match' hm hA hB
end Berkeley.WGraph
