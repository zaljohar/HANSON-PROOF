import Boffa.InternalSequenceCons
import Boffa.InternalLexProducts
import Boffa.InternalWellOrderImage

/-! Shortlex on the ground's internally finite sequences. The
fixed-length induction uses the model's own natural numbers. -/
namespace Boffa.InternalFiniteSequenceWellOrder

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas InternalOrdinals
  InternalOmega InternalFiniteSequences InternalSequenceCons InternalWellOrders
  InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

def SameBefore (E : M → M → Prop) (f g i : M) : Prop :=
  ∀ j, E j i → ∀ z, Rel E f j z ↔ Rel E g j z

def Earlier (E : M → M → Prop) (r f g : M) : Prop :=
  ∃ i x y, Rel E f i x ∧ Rel E g i y ∧ Rel E r x y ∧ SameBefore E f g i

def earlierFormula : Formula 3 :=
  ((relAt 3 2 1).and ((relAt 4 2 0).and ((relAt 5 1 0).and
    ((Formula.member 0 3).implies ((relAt 5 1 0).iff (relAt 6 1 0)).all).all))).exists_.exists_.exists_

@[simp] theorem realize_earlierFormula (v : Fin 3 → M) :
    Realize E earlierFormula v ↔ Earlier E (v 2) (v 0) (v 1) := by
  simp only [earlierFormula,realize_exists,realize_and,Realize,realize_relAt,realize_iff,Earlier,SameBefore]
  rfl

def earlierAt {n : ℕ} (r f g : Fin n) : Formula n :=
  earlierFormula.rename (ternaryVars f g r)

@[simp] theorem realize_earlierAt {n : ℕ} (r f g : Fin n) (v : Fin n → M) :
    Realize E (earlierAt r f g) v ↔ Earlier E (v r) (v f) (v g) := by
  rw [earlierAt,realize_rename,realize_earlierFormula]
  rfl

theorem earlier_cons {r A n f g f' g' a b : M} (hn : E n (omega hz))
    (hf : IsFunction E f n A) (_hg : IsFunction E g n A)
    (hc : Cons E f' a f) (hd : Cons E g' b g) (ha : E a A) (_hb : E b A) :
    Earlier E r f' g' ↔ Rel E r a b ∨ (a = b ∧ Earlier E r f g) := by
  have hno := natural_isOrdinal hz hn
  have key {k : M} (hk : E k n) :
      SameBefore E f' g' (succ hz k) ↔ a = b ∧ SameBefore E f g k := by
    have hko := isOrdinal_of_mem hno hk
    constructor
    · intro h
      refine ⟨(rel_cons_empty hz hd a).mp ((h (empty hz) (empty_mem_succ hz hko) a).mp
        ((rel_cons_empty hz hc a).mpr rfl)),?_⟩
      intro j hj z
      exact (rel_cons_succ hz (isOrdinal_of_mem hko hj) hc z).symm.trans
        ((h (succ hz j) ((succ_mem_succ_iff hz hko).mpr hj) z).trans
          (rel_cons_succ hz (isOrdinal_of_mem hko hj) hd z))
    · rintro ⟨he,h⟩ j hj z
      rcases index_cases hz (omega_transitive hz n hn k hk) hj with rfl | ⟨l,hl,rfl⟩
      · exact (rel_cons_empty hz hc z).trans ((show z = a ↔ z = b by rw [he]).trans
          (rel_cons_empty hz hd z).symm)
      · exact (rel_cons_succ hz (isOrdinal_of_mem hko hl) hc z).trans
          ((h l hl z).trans (rel_cons_succ hz (isOrdinal_of_mem hko hl) hd z).symm)
  constructor
  · rintro ⟨i,x,y,hx,hy,hlt,hs⟩
    have hi := (rel_typed hz (cons_function hz hn hf ha hc).1.1 hx).1
    rcases index_cases hz hn hi with rfl | ⟨k,hk,rfl⟩
    · exact Or.inl (((rel_cons_empty hz hc x).mp hx) ▸ ((rel_cons_empty hz hd y).mp hy) ▸ hlt)
    · have hko := isOrdinal_of_mem hno hk
      obtain ⟨he,hs'⟩ := (key hk).mp hs
      exact Or.inr ⟨he,k,x,y,(rel_cons_succ hz hko hc x).mp hx,
        (rel_cons_succ hz hko hd y).mp hy,hlt,hs'⟩
  · rintro (h | ⟨he,k,x,y,hx,hy,hlt,hs⟩)
    · exact ⟨empty hz,a,b,(rel_cons_empty hz hc a).mpr rfl,
        (rel_cons_empty hz hd b).mpr rfl,h,fun j hj => (mem_empty hz j hj).elim⟩
    · have hk := (rel_typed hz hf.1.1 hx).1
      have hko := isOrdinal_of_mem hno hk
      exact ⟨succ hz k,x,y,(rel_cons_succ hz hko hc x).mpr hx,
        (rel_cons_succ hz hko hd y).mpr hy,hlt,(key hk).mpr ⟨he,hs⟩⟩

theorem exists_length_set (n A : M) (hn : E n (omega hz)) :
    ∃ L, ∀ f, E f L ↔ IsFunction E f n A := by
  obtain ⟨L,hL⟩ := hz.separation 2 functionFormula (params2 n A) (finiteSequences hz A)
  refine ⟨L,fun f => ?_⟩
  rw [hL,realize_functionFormula]
  exact ⟨And.right,fun h => ⟨(mem_finiteSequences hz A f).mpr ((finiteSequence_iff hz f A).mpr
    ⟨n,hn,h⟩),h⟩⟩

/-- The successor step is the image of the lexicographic product of
the alphabet and the well-ordered shorter sequences. -/
theorem successor_order {r A n L L' R : M} (hr : IsWellOrder E r A) (hn : E n (omega hz))
    (hs : ∀ f, E f L ↔ IsFunction E f n A)
    (hs' : ∀ f, E f L' ↔ IsFunction E f (succ hz n) A)
    (hR : ∀ f g, Rel E R f g ↔ E f L ∧ E g L ∧ Earlier E r f g)
    (hw : IsWellOrder E R L) :
    ∃ R', (∀ f g, Rel E R' f g ↔ E f L' ∧ E g L' ∧ Earlier E r f g) ∧ IsWellOrder E R' L' := by
  let P := product hz A L
  let W := InternalLexProducts.order hz r R A L
  have hW := InternalLexProducts.wellOrder hz hr hw
  let φ : Formula 2 := ((orderedPairAt 2 1 0).and (consAt 3 1 0)).exists_.exists_
  let F := graph hz φ Fin.elim0 P L'
  have fg x t : Rel E F x t ↔ E x P ∧ E t L' ∧
      ∃ a f, IsOrderedPair E x a f ∧ Cons E t a f := by
    rw [show F = graph hz φ Fin.elim0 P L' from rfl,rel_graph hz]
    simp only [φ,realize_exists,realize_and,realize_orderedPairAt,realize_consAt]
    rfl
  have hF : IsPartialFunction E F P L' := by
    refine ⟨graph_relation hz φ Fin.elim0 _ _,?_⟩
    intro x t u ht hu
    obtain ⟨_,_,a,f,ha,hc⟩ := (fg x t).mp ht
    obtain ⟨_,_,b,g,hb,hd⟩ := (fg x u).mp hu
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz a f b g).mp
      (((isOrderedPair_iff hz _ _ _).mp ha).symm.trans ((isOrderedPair_iff hz _ _ _).mp hb))
    exact cons_unique hz hc hd
  have onto t (ht : E t L') : ∃ x, Rel E F x t := by
    obtain ⟨a,f,ha,hf,hc⟩ := exists_head_tail hz hn ((hs' t).mp ht)
    exact ⟨orderedPair hz a f,(fg _ _).mpr
      ⟨(mem_product hz _ A L).mpr ⟨a,ha,f,(hs f).mpr hf,rfl⟩,ht,a,f,
        (isOrderedPair_iff hz _ _ _).mpr rfl,hc⟩⟩
  have parts {a f t : M} (h : Rel E F (orderedPair hz a f) t) : Cons E t a f := by
    obtain ⟨_,_,b,g,hp,hc⟩ := (fg _ _).mp h
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz a f b g).mp ((isOrderedPair_iff hz _ _ _).mp hp)
    exact hc
  have inject {x y t} (hx : Rel E F x t) (hy : Rel E F y t) : x = y := by
    obtain ⟨a,ha,f,hf,rfl⟩ := (mem_product hz x A L).mp ((fg x t).mp hx).1
    obtain ⟨b,hb,g,hg,rfl⟩ := (mem_product hz y A L).mp ((fg y t).mp hy).1
    have h₁ := parts hx
    have h₂ := parts hy
    have he := cons_head_unique hz h₁ h₂
    have ho := natural_isOrdinal hz hn
    have hf' := tail_of_cons hz ho ((hs f).mp hf).1.1 h₁
    have hg' := tail_of_cons hz ho ((hs g).mp hg).1.1 h₂
    rw [he,tail_unique hz hf' hg']
  let R' := InternalWellOrderImage.order hz W F L'
  refine ⟨R',fun t u => ?_,InternalWellOrderImage.wellOrder hz hW hF onto⟩
  rw [InternalWellOrderImage.rel_order]
  refine and_congr_right (fun ht => and_congr_right (fun hu => ?_))
  obtain ⟨x,hx⟩ := onto t ht
  obtain ⟨y,hy⟩ := onto u hu
  have isLeast {x t} (hx : Rel E F x t) : InternalWellOrderImage.LeastPreimage E W F x t :=
    ⟨hx,fun y hy h => hW.1 x (rel_typed hz hF.1 hx).1 (inject hy hx ▸ h)⟩
  have reduce : InternalWellOrderImage.ImageLess E W F t u ↔ Rel E W x y := by
    constructor
    · rintro ⟨x',y',hx',hy',hlt⟩
      exact inject hx'.1 hx ▸ inject hy'.1 hy ▸ hlt
    · exact fun h => ⟨x,y,isLeast hx,isLeast hy,h⟩
  obtain ⟨a,ha,f,hf,rfl⟩ := (mem_product hz x A L).mp ((fg x t).mp hx).1
  obtain ⟨b,hb,g,hg,rfl⟩ := (mem_product hz y A L).mp ((fg y u).mp hy).1
  rw [reduce,InternalLexProducts.order_spec,earlier_cons hz hn ((hs f).mp hf) ((hs g).mp hg)
    (parts hx) (parts hy) ha hb]
  have hp := (mem_product hz (orderedPair hz a f) A L).mpr ⟨a,ha,f,hf,rfl⟩
  have hq := (mem_product hz (orderedPair hz b g) A L).mpr ⟨b,hb,g,hg,rfl⟩
  simp only [hp,hq,true_and,InternalLexProducts.lex_pair hz,hR,hf,hg]

def LengthOrder (E : M → M → Prop) (n A r : M) : Prop :=
  ∃ L R, (∀ f, E f L ↔ IsFunction E f n A) ∧
    (∀ f g, Rel E R f g ↔ E f L ∧ E g L ∧ Earlier E r f g) ∧ IsWellOrder E R L

def lengthOrderFormula : Formula 3 :=
  ((wellOrderAt 0 1).and
    (((Formula.member 0 2).iff (functionFormula.rename (ternaryVars 0 3 4))).all.and
      ((relAt 2 1 0).iff
        ((Formula.member 1 3).and ((Formula.member 0 3).and (earlierAt 6 1 0)))).all.all)).exists_.exists_

@[simp] theorem realize_lengthOrderFormula (v : Fin 3 → M) :
    Realize E lengthOrderFormula v ↔ LengthOrder E (v 0) (v 1) (v 2) := by
  simp only [lengthOrderFormula,realize_exists,realize_and,realize_wellOrderAt,Realize,
    realize_iff,realize_rename,realize_functionFormula,realize_relAt,realize_earlierAt,LengthOrder]
  change (∃ L R, IsWellOrder E R L ∧ (∀ f, E f L ↔ IsFunction E f (v 0) (v 1)) ∧
    (∀ f g, Rel E R f g ↔ E f L ∧ E g L ∧ Earlier E (v 2) f g)) ↔ _
  exact ⟨fun ⟨L,R,hwo,hL,hR⟩ => ⟨L,R,hL,hR,hwo⟩,
    fun ⟨L,R,hL,hR,hwo⟩ => ⟨L,R,hwo,hL,hR⟩⟩

theorem fixed_length {r A : M} (hr : IsWellOrder E r A) (n : M) (hn : E n (omega hz)) :
    LengthOrder E n A r := by
  apply (realize_lengthOrderFormula (extend n (params2 A r))).mp
  refine omega_induction hz lengthOrderFormula (params2 A r) ?_ ?_ n hn
  · apply (realize_lengthOrderFormula _).mpr
    obtain ⟨L,hL⟩ := exists_length_set hz (empty hz) A (empty_mem_omega hz)
    have allEmpty {f} (hf : E f L) : f = empty hz := by
      apply hz.extensionality
      intro x
      exact ⟨fun hx => by
        obtain ⟨i,hi,_,_,_⟩ := ((hL f).mp hf).1.1 x hx
        exact (mem_empty hz i hi).elim,
        fun h => (mem_empty hz x h).elim⟩
    have noRel x y : ¬ Rel E (empty hz) x y :=
      fun ⟨z,_,hz'⟩ => mem_empty hz z hz'
    refine ⟨L,empty hz,hL,fun f g => ?_,(fun x _ => noRel x x),?_,?_,?_⟩
    · refine ⟨fun h => (noRel _ _ h).elim,fun ⟨hf,_,i,x,_,hfx,_,_,_⟩ => ?_⟩
      exact (mem_empty hz i (rel_typed hz ((hL f).mp hf).1.1 hfx).1).elim
    · exact fun x y _ _ _ _ h _ => (noRel x y h).elim
    · exact fun x y hx hy => Or.inr (Or.inl ((allEmpty hx).trans (allEmpty hy).symm))
    · rintro S _ ⟨x,hx⟩
      exact ⟨x,hx,fun y _ => noRel y x⟩
  · intro i hi h
    obtain ⟨L,R,hL,hR,hwo⟩ := (realize_lengthOrderFormula _).mp h
    obtain ⟨L',hL'⟩ := exists_length_set hz (succ hz i) A (succ_mem_omega hz hi)
    obtain ⟨R',hR',hwo'⟩ := successor_order hz hr hi hL hL' hR hwo
    exact (realize_lengthOrderFormula _).mpr ⟨L',R',hL',hR',hwo'⟩

def Shortlex (E : M → M → Prop) (r A f g : M) : Prop :=
  ∃ i j, IsFunction E f i A ∧ IsFunction E g j A ∧
    (E i j ∨ (i = j ∧ Earlier E r f g))

def shortlexFormula : Formula 4 :=
  ((functionFormula.rename (ternaryVars 2 1 5)).and
    ((functionFormula.rename (ternaryVars 3 0 5)).and
      ((Formula.member 1 0).or ((Formula.equal 1 0).and (earlierAt 4 2 3))))).exists_.exists_

@[simp] theorem realize_shortlexFormula (v : Fin 4 → M) :
    Realize E shortlexFormula v ↔ Shortlex E (v 2) (v 3) (v 0) (v 1) := by
  simp only [shortlexFormula,realize_exists,realize_and,realize_rename,realize_functionFormula,
    realize_or,realize_earlierAt,Realize,Shortlex]
  rfl

noncomputable def order (r A : M) : M :=
  graph hz shortlexFormula (params2 r A) (finiteSequences hz A) (finiteSequences hz A)

theorem rel_order (r A f g : M) :
    Rel E (order hz r A) f g ↔ E f (finiteSequences hz A) ∧ E g (finiteSequences hz A) ∧ Shortlex E r A f g := by
  rw [order,rel_graph hz,realize_shortlexFormula]
  rfl

theorem shortlex_spec {r A f g i j : M}
    (hi : E i (omega hz)) (hj : E j (omega hz))
    (hf : IsFunction E f i A) (hg : IsFunction E g j A) :
    Rel E (order hz r A) f g ↔ E i j ∨ (i = j ∧ Earlier E r f g) := by
  have ht n h (f : M) (hf : IsFunction E f n A) : E f (finiteSequences hz A) :=
    (mem_finiteSequences hz A f).mpr ((finiteSequence_iff hz f A).mpr ⟨n,h,hf⟩)
  rw [rel_order]
  refine ⟨fun ⟨_,_,i',j',hf',hg',hc⟩ => ?_,fun h => ⟨ht i hi f hf,ht j hj g hg,i,j,hf,hg,h⟩⟩
  have dom {f i : M} (hf : IsFunction E f i A) : IsDomain E i f :=
    fun a => ⟨hf.2 a,fun ⟨b,h⟩ => (rel_typed hz hf.1.1 h).1⟩
  exact domain_unique hz (dom hf') (dom hf) ▸ domain_unique hz (dom hg') (dom hg) ▸ hc

theorem wellOrder {r A : M} (hr : IsWellOrder E r A) :
    IsWellOrder E (order hz r A) (finiteSequences hz A) := by
  let S := finiteSequences hz A
  have read f (hf : E f S) := (finiteSequence_iff hz f A).mp ((mem_finiteSequences hz A f).mp hf)
  have wt i (hi : E i (omega hz)) := fixed_length hz hr i hi
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf h
    obtain ⟨i,hi,hf'⟩ := read f hf
    obtain ⟨L,R,hL,hR,hwo⟩ := wt i hi
    have hfL := (hL f).mpr hf'
    rcases (shortlex_spec hz hi hi hf' hf').mp h with h | ⟨_,h⟩
    · exact not_mem_self hz i h
    · exact hwo.1 f hfL ((hR f f).mpr ⟨hfL,hfL,h⟩)
  · intro f g h hf hg hh hfg hgh
    obtain ⟨i,hi,hf'⟩ := read f hf
    obtain ⟨j,hj,hg'⟩ := read g hg
    obtain ⟨k,hk,hh'⟩ := read h hh
    apply (shortlex_spec hz hi hk hf' hh').mpr
    rcases (shortlex_spec hz hi hj hf' hg').mp hfg with h₁ | ⟨rfl,h₁⟩
    · rcases (shortlex_spec hz hj hk hg' hh').mp hgh with h₂ | ⟨rfl,_⟩
      · exact Or.inl ((natural_isOrdinal hz hk).1 j h₂ i h₁)
      · exact Or.inl h₁
    · rcases (shortlex_spec hz hi hk hg' hh').mp hgh with h₂ | ⟨rfl,h₂⟩
      · exact Or.inl h₂
      · obtain ⟨L,R,hL,hR,hwo⟩ := wt i hi
        have wf := (hL f).mpr hf'
        have wg := (hL g).mpr hg'
        have wh := (hL h).mpr hh'
        exact Or.inr ⟨rfl,((hR f h).mp
          (hwo.2.1 f g h wf wg wh ((hR f g).mpr ⟨wf,wg,h₁⟩) ((hR g h).mpr ⟨wg,wh,h₂⟩))).2.2⟩
  · intro f g hf hg
    obtain ⟨i,hi,hf'⟩ := read f hf
    obtain ⟨j,hj,hg'⟩ := read g hg
    rcases (omega_isOrdinal hz).2.2 i hi j hj with h | rfl | h
    · exact Or.inl ((shortlex_spec hz hi hj hf' hg').mpr (Or.inl h))
    · obtain ⟨L,R,hL,hR,hwo⟩ := wt i hi
      rcases hwo.2.2.1 f g ((hL f).mpr hf') ((hL g).mpr hg') with h | h | h
      · exact Or.inl ((shortlex_spec hz hi hi hf' hg').mpr (Or.inr ⟨rfl,((hR f g).mp h).2.2⟩))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((shortlex_spec hz hi hi hg' hf').mpr (Or.inr ⟨rfl,((hR g f).mp h).2.2⟩)))
    · exact Or.inr (Or.inr ((shortlex_spec hz hj hi hg' hf').mpr (Or.inl h)))
  · intro T hT ⟨f,hf⟩
    let φ : Formula 3 :=
      ((Formula.member 0 2).and (functionFormula.rename (ternaryVars 0 1 3))).exists_
    have spec i : Realize E φ (extend i (params2 T A)) ↔ ∃ g, E g T ∧ IsFunction E g i A := by
      simp only [φ,realize_exists,realize_and,Realize,realize_rename,realize_functionFormula]
      rfl
    obtain ⟨j,hj,hf'⟩ := read f (hT f hf)
    obtain ⟨i,⟨hi,hiT,himin⟩,_⟩ := definable_min hz (omega hz) (omega_isOrdinal hz) φ (params2 T A)
      ⟨j,hj,(spec j).mpr ⟨f,hf,hf'⟩⟩
    obtain ⟨L,R,hL,hR,hwo⟩ := wt i hi
    obtain ⟨U,hU⟩ := hz.separation 2 functionFormula (params2 i A) T
    have ts g : E g U ↔ E g T ∧ IsFunction E g i A := by
      rw [hU,realize_functionFormula]
      rfl
    obtain ⟨g,hg,hmin⟩ := hwo.2.2.2 U (fun g hg => (hL g).mpr ((ts g).mp hg).2)
      (by obtain ⟨g,hg,hgi⟩ := (spec i).mp hiT; exact ⟨g,(ts g).mpr ⟨hg,hgi⟩⟩)
    obtain ⟨hgT,hgi⟩ := (ts g).mp hg
    refine ⟨g,hgT,fun h hh hlt => ?_⟩
    obtain ⟨k,hk,hh'⟩ := read h (hT h hh)
    rcases (shortlex_spec hz hk hi hh' hgi).mp hlt with hki | ⟨rfl,he⟩
    · exact himin k hk ((spec k).mpr ⟨h,hh,hh'⟩) hki
    · exact hmin h ((ts h).mpr ⟨hh,hh'⟩) ((hR h g).mpr ⟨(hL h).mpr hh',(hL g).mpr hgi,he⟩)

end Boffa.InternalFiniteSequenceWellOrder
