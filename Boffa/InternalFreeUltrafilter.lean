import Boffa.InternalChoiceWellOrdering
import Boffa.InternalFunctionRestrictions
import Boffa.InternalHistoryInvariant
import Boffa.InternalCompatibleUnions
import Boffa.InternalStageExtension

/-! An actual free ultrafilter in an arbitrary ZFC structure. The greedy
construction runs over an internal well-order of the actual power set of
omega. At each step either adjoining the enumerated set preserves
properness or its complement is already present. -/
namespace Boffa.InternalFreeUltrafilter

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalChoice InternalWellOrdering InternalTransfiniteRecursion InternalFunctionRestrictions
  InternalInduction InternalHistoryInvariant InternalStageMatching

universe u
variable {M : Type u} {E : M → M → Prop}

structure Proper (E : M → M → Prop) (w : M) (P : M → Prop) : Prop where
  typed : ∀ a, P a → Subset E a w
  whole : P w
  nonempty : ∀ a, P a → ∃ x, E x a
  upward : ∀ a b, P a → Subset E a b → Subset E b w → P b
  refineBoth : ∀ a b, P a → P b → ∃ c, P c ∧ Subset E c a ∧ Subset E c b

def Complement (E : M → M → Prop) (w a b : M) : Prop :=
  ∀ x, E x b ↔ E x w ∧ ¬ E x a

structure Free (E : M → M → Prop) (w ωfilter : M) : Prop where
  proper : Proper E w (fun a => E a ωfilter)
  decides : ∀ a, Subset E a w → E a ωfilter ∨ ∃ b, E b ωfilter ∧ Complement E w a b
  tails : ∀ a, Subset E a w → (∃ n, E n w ∧ ∀ x, E x w → E n x → E x a) → E a ωfilter

def TailSet (E : M → M → Prop) (w a : M) : Prop :=
  ∃ n, E n w ∧ ∀ x, E x w → E n x → E x a

def tailSetAt {k} (w a : Fin k) : Formula k :=
  ((Formula.member 0 w.succ).and
    (.all ((Formula.member 0 w.succ.succ).implies
      ((Formula.member 1 0).implies (Formula.member 0 a.succ.succ))))).exists_

theorem realize_tailSetAt {k} (w a : Fin k) (e : Fin k → M) :
    Realize E (tailSetAt w a) e ↔ TailSet E (e w) (e a) := by
  simp only [tailSetAt,TailSet,realize_exists,realize_and,Realize]
  rfl

theorem exists_tail_filter (hz : ZFModel E) :
    ∃ b, ∀ a, E a b ↔ Subset E a (omega hz) ∧ TailSet E (omega hz) a := by
  obtain ⟨b,hb⟩ := hz.separation 1 (tailSetAt 1 0) (extend (omega hz) Fin.elim0)
    (power hz (omega hz))
  exact ⟨b,fun a => (hb a).trans (and_congr (mem_power hz a _) (realize_tailSetAt 1 0 _))⟩

theorem exists_meet (hz : ZFModel E) (a b : M) :
    ∃ c, ∀ x, E x c ↔ E x a ∧ E x b := by
  obtain ⟨c,hc⟩ := hz.separation 1 (Formula.member 0 1) (extend b Fin.elim0) a
  exact ⟨c,hc⟩

theorem exists_complement (hz : ZFModel E) (w a : M) :
    ∃ b, Complement E w a b := by
  obtain ⟨b,hb⟩ := hz.separation 1 (Formula.member 0 1).neg (extend a Fin.elim0) w
  exact ⟨b,fun x => (hb x).trans (and_congr_right (fun _ => realize_neg _ _))⟩

theorem tail_proper (hz : ZFModel E) {b : M}
    (hb : ∀ a, E a b ↔ Subset E a (omega hz) ∧ TailSet E (omega hz) a) :
    Proper E (omega hz) (fun a => E a b) := by
  refine ⟨fun a ha => ((hb a).mp ha).1,?_,?_,?_,?_⟩
  · exact (hb _).mpr ⟨fun _ h => h,empty hz,empty_mem_omega hz,fun _ hx _ => hx⟩
  · intro a ha
    obtain ⟨n,hn,ht⟩ := ((hb a).mp ha).2
    exact ⟨succ hz n,ht _ (succ_mem_omega hz hn) ((mem_succ hz _ _).mpr (Or.inr rfl))⟩
  · intro a t ha hat ht
    obtain ⟨n,hn,hn'⟩ := ((hb a).mp ha).2
    exact (hb _).mpr ⟨ht,n,hn,fun x hx hnx => hat x (hn' x hx hnx)⟩
  · intro a t ha ht
    obtain ⟨n,hn,han⟩ := ((hb a).mp ha).2
    obtain ⟨m,hm,htm⟩ := ((hb t).mp ht).2
    obtain ⟨r,hr,hnr,hmr⟩ := fresh_stage hz hn hm
    obtain ⟨c,hc⟩ := exists_meet hz a t
    have hca : Subset E c a := fun x hx => ((hc x).mp hx).1
    have hct : Subset E c t := fun x hx => ((hc x).mp hx).2
    refine ⟨c,(hb c).mpr ⟨fun x hx => ((hb a).mp ha).1 x (hca x hx),r,hr,?_⟩,hca,hct⟩
    intro x hx hrx
    have ho := natural_isOrdinal hz hx
    exact (hc x).mpr ⟨han x hx (ho.1 r hrx n hnr),htm x hx (ho.1 r hrx m hmr)⟩

def forcesMeet (E : M → M → Prop) (a s b : M) : Prop :=
  ∀ x, E x a → E x s → E x b

def addSet (E : M → M → Prop) (w s : M) (P : M → Prop) (b : M) : Prop :=
  Subset E b w ∧
    ((∀ a, P a → ∃ x, E x a ∧ E x s) → ∃ a, P a ∧ forcesMeet E a s b) ∧
    ((¬ ∀ a, P a → ∃ x, E x a ∧ E x s) → P b)

theorem add_extends {w s : M} {P : M → Prop} (h : ∀ a, P a → Subset E a w) {b : M}
    (hb : P b) : addSet E w s P b :=
  ⟨h b hb,fun _ => ⟨b,hb,fun _ h _ => h⟩,fun _ => hb⟩

theorem proper_add {w s : M} {P : M → Prop}
    (hz : ZFModel E) (h : Proper E w P) : Proper E w (addSet E w s P) := by
  classical
  by_cases hs : ∀ a, P a → ∃ x, E x a ∧ E x s
  · have H (b : M) : addSet E w s P b ↔ Subset E b w ∧ ∃ a, P a ∧ forcesMeet E a s b :=
      ⟨fun q => ⟨q.1,q.2.1 hs⟩,fun q => ⟨q.1,fun _ => q.2,fun h => False.elim (h hs)⟩⟩
    refine ⟨fun b hb => ((H b).mp hb).1,add_extends h.typed h.whole,?_,?_,?_⟩
    · intro b hb
      obtain ⟨_,a,ha,hab⟩ := (H b).mp hb
      obtain ⟨x,hxa,hxs⟩ := hs a ha
      exact ⟨x,hab x hxa hxs⟩
    · intro a b ha hab hb
      obtain ⟨_,q,hq,hqa⟩ := (H a).mp ha
      exact (H b).mpr ⟨hb,q,hq,fun x hx hs => hab x (hqa x hx hs)⟩
    · intro a b ha hb
      obtain ⟨ha',q,hq,hqa⟩ := (H a).mp ha
      obtain ⟨_,r,hr,hrb⟩ := (H b).mp hb
      obtain ⟨s',hs',hsq,hsr⟩ := h.refineBoth q r hq hr
      obtain ⟨c,hc⟩ := exists_meet hz a b
      have hca : Subset E c a := fun x hx => ((hc x).mp hx).1
      refine ⟨c,(H c).mpr ⟨fun x hx => ha' x (hca x hx),s',hs',?_⟩,hca,
        fun x hx => ((hc x).mp hx).2⟩
      exact fun x hx hxs => (hc x).mpr ⟨hqa x (hsq x hx) hxs,hrb x (hsr x hx) hxs⟩
  · have e : addSet E w s P = P := funext fun a =>
      propext ⟨fun ha => ha.2.2 hs,add_extends h.typed⟩
    rw [e]
    exact h

theorem add_decides (hz : ZFModel E) {w s : M} {P : M → Prop}
    (h : Proper E w P) (hs : Subset E s w) :
    addSet E w s P s ∨ ∃ b, addSet E w s P b ∧ Complement E w s b := by
  classical
  by_cases hfit : ∀ a, P a → ∃ x, E x a ∧ E x s
  · exact Or.inl ⟨hs,fun _ => ⟨w,h.whole,fun _ _ hx => hx⟩,fun h => False.elim (h hfit)⟩
  · obtain ⟨a,ha⟩ := not_forall.mp hfit
    have ha' := (Classical.not_imp.mp ha).1
    have hn' := (Classical.not_imp.mp ha).2
    obtain ⟨b,hb⟩ := exists_complement hz w s
    have hbw : Subset E b w := fun x hx => ((hb x).mp hx).1
    have hab : Subset E a b := fun x hx => (hb x).mpr ⟨h.typed a ha' x hx,fun hs => hn' ⟨x,hx,hs⟩⟩
    exact Or.inr ⟨b,add_extends h.typed (h.upward a b ha' hab hbw),hb⟩


def Pool (E : M → M → Prop) (base g i a : M) : Prop :=
  E a base ∨ ∃ j P, E j i ∧ Rel E g j P ∧ E a P

def poolAt {k} (base g i a : Fin k) : Formula k :=
  (Formula.member a base).or
    (((Formula.member 1 i.succ.succ).and
      ((relAt g.succ.succ 1 0).and (Formula.member a.succ.succ 0))).exists_.exists_)

theorem realize_poolAt {k} (base g i a : Fin k) (env : Fin k → M) :
    Realize E (poolAt base g i a) env ↔ Pool E (env base) (env g) (env i) (env a) := by
  simp only [poolAt,Pool,realize_or,realize_exists,realize_and,Realize,realize_relAt]
  rfl

def addAt {k} (w s base g i b : Fin k) : Formula k :=
  let safe := Formula.all ((poolAt base.succ g.succ i.succ 0).implies
    (((Formula.member 0 1).and (Formula.member 0 s.succ.succ)).exists_))
  let witness := Formula.exists_ ((poolAt base.succ g.succ i.succ 0).and
    (.all ((Formula.member 0 1).implies
      ((Formula.member 0 s.succ.succ).implies (Formula.member 0 b.succ.succ)))))
  (subsetAt b w).and ((safe.implies witness).and (safe.neg.implies (poolAt base g i b)))

theorem realize_addAt {k} (w s base g i b : Fin k) (env : Fin k → M) :
    Realize E (addAt w s base g i b) env ↔
      addSet E (env w) (env s) (Pool E (env base) (env g) (env i)) (env b) := by
  simp only [addAt,addSet,forcesMeet,realize_neg,realize_and,realize_exists,
    realize_subsetAt,realize_poolAt,Realize]
  rfl

def FilterStep (E : M → M → Prop) (w base e i g P : M) : Prop :=
  ∃ s, Rel E e i s ∧ ∀ a, E a P ↔ addSet E w s (Pool E base g i) a

/-- Slots `[i,g,P,w,base,e]`. -/
def filterStepFormula : Formula 6 :=
  ((relAt 6 1 0).and
    (.all ((Formula.member 0 4).iff (addAt 5 1 6 3 2 0)))).exists_

theorem realize_filterStep (env : Fin 6 → M) :
    Realize E filterStepFormula env ↔ FilterStep E (env 3) (env 4) (env 5) (env 0) (env 1) (env 2) := by
  simp only [filterStepFormula,FilterStep,realize_exists,realize_and,realize_relAt,
    Realize,realize_iff,realize_addAt]
  rfl

def properAt {k} (w P : Fin k) : Formula k :=
  let typed := Formula.all ((Formula.member 0 P.succ).implies (subsetAt 0 w.succ))
  let inhabited := Formula.all ((Formula.member 0 P.succ).implies (Formula.member 0 1).exists_)
  let upper := Formula.all (.all ((Formula.member 1 P.succ.succ).implies
    ((subsetAt 1 0).implies ((subsetAt 0 w.succ.succ).implies (Formula.member 0 P.succ.succ)))))
  let directed := Formula.all (.all ((Formula.member 1 P.succ.succ).implies
    ((Formula.member 0 P.succ.succ).implies
      (((Formula.member 0 P.succ.succ.succ).and ((subsetAt 0 2).and (subsetAt 0 1))).exists_))))
  typed.and ((Formula.member w P).and (inhabited.and (upper.and directed)))

theorem realize_properAt {k} (w P : Fin k) (e : Fin k → M) :
    Realize E (properAt w P) e ↔ Proper E (e w) (fun a => E a (e P)) := by
  simp only [properAt,realize_and,Realize,realize_exists,realize_subsetAt]
  constructor
  · exact fun ⟨h₁,h₂,h₃,h₄,h₅⟩ => ⟨h₁,h₂,h₃,h₄,h₅⟩
  · exact fun h => ⟨h.typed,h.whole,h.nonempty,h.upward,h.refineBoth⟩

/-- Slots `[i,f,w]`. -/
def goodFilterAtIndex : Formula 3 :=
  .all ((relAt 2 1 0).implies (properAt 3 0))

theorem realize_goodFilterAtIndex (env : Fin 3 → M) :
    Realize E goodFilterAtIndex env ↔ ∀ P, Rel E (env 1) (env 0) P →
      Proper E (env 2) (fun a => E a P) := by
  simp only [goodFilterAtIndex,Realize,realize_relAt,realize_properAt]
  rfl

theorem pool_proper (hz : ZFModel E) {w base f i : M} (hi : IsOrdinal E i)
    (hbase : Proper E w (fun a => E a base))
    (hvalues : ∀ j P, E j i → Rel E f j P → Proper E w (fun a => E a P))
    (hfunc : IsFunctional E f)
    (hbase' : ∀ j P, E j i → Rel E f j P → Subset E base P)
    (hgrows : ∀ j k P Q, E j i → E k i → E j k → Rel E f j P → Rel E f k Q → Subset E P Q) :
    Proper E w (Pool E base f i) := by
  have source (a : M) (ha : Pool E base f i a) :
      ∃ P, E a P ∧ Proper E w (fun b => E b P) ∧ (∀ b, E b P → Pool E base f i b) := by
    rcases ha with h | ⟨j,P,hj,hjP,haP⟩
    · exact ⟨base,h,hbase,fun _ h => Or.inl h⟩
    · exact ⟨P,haP,hvalues j P hj hjP,fun b hb => Or.inr ⟨j,P,hj,hjP,hb⟩⟩
  refine ⟨?_,Or.inl hbase.whole,?_,?_,?_⟩
  · intro a ha
    obtain ⟨P,haP,hP,_⟩ := source a ha
    exact hP.typed a haP
  · intro a ha
    obtain ⟨P,haP,hP,_⟩ := source a ha
    exact hP.nonempty a haP
  · intro a b ha hab hb
    obtain ⟨P,haP,hP,hpool⟩ := source a ha
    exact hpool b (hP.upward a b haP hab hb)
  · intro a b ha hb
    suffices ∃ P, E a P ∧ E b P ∧ Proper E w (fun c => E c P) ∧
        (∀ c, E c P → Pool E base f i c) by
      obtain ⟨P,ha,hb,hP,hpool⟩ := this
      obtain ⟨c,hc,hca,hcb⟩ := hP.refineBoth a b ha hb
      exact ⟨c,hpool c hc,hca,hcb⟩
    rcases ha with ha | ⟨j,P,hj,hjP,haP⟩ <;> rcases hb with hb | ⟨k,Q,hk,hkQ,hbQ⟩
    · exact ⟨base,ha,hb,hbase,fun _ hc => Or.inl hc⟩
    · exact ⟨Q,hbase' k Q hk hkQ a ha,hbQ,hvalues k Q hk hkQ,fun c hc => Or.inr ⟨k,Q,hk,hkQ,hc⟩⟩
    · exact ⟨P,haP,hbase' j P hj hjP b hb,hvalues j P hj hjP,fun c hc => Or.inr ⟨j,P,hj,hjP,hc⟩⟩
    · rcases ordinal_trichotomy hz (isOrdinal_of_mem hi hj) (isOrdinal_of_mem hi hk) with h | h | h
      · exact ⟨Q,hgrows j k P Q hj hk h hjP hkQ a haP,hbQ,hvalues k Q hk hkQ,
          fun c hc => Or.inr ⟨k,Q,hk,hkQ,hc⟩⟩
      · subst k
        have e := hfunc j P Q hjP hkQ
        exact ⟨Q,e ▸ haP,hbQ,hvalues j Q hk hkQ,fun c hc => Or.inr ⟨j,Q,hk,hkQ,hc⟩⟩
      · exact ⟨P,haP,hgrows k j Q P hk hj h hkQ hjP b hbQ,hvalues j P hj hjP,
          fun c hc => Or.inr ⟨j,P,hj,hjP,hc⟩⟩

theorem extend_to_ultrafilter (hz : ZFModel E) (hc : Choice E) {w base : M}
    (hbase : Proper E w (fun a => E a base)) :
    ∃ U, Proper E w (fun a => E a U) ∧ Subset E base U ∧
      ∀ s, Subset E s w → E s U ∨ ∃ b, E b U ∧ Complement E w s b := by
  obtain ⟨α,e,hα,he⟩ := InternalChoiceWellOrdering.exists_ordinal_bijection hz hc (power hz w)
  let params : Fin 3 → M := extend w (extend base (extend e Fin.elim0))
  obtain ⟨f,hf⟩ := exists_recursion hz hα filterStepFormula params (by
    intro i hi g hg
    obtain ⟨s,hs⟩ := he.1.1.2 i hi
    obtain ⟨P,hP⟩ := hz.separation 5 (addAt 1 2 3 4 5 0)
      (extend w (extend s (extend base (extend g (extend i Fin.elim0))))) (power hz w)
    have hP' : ∀ a, E a P ↔ addSet E w s (Pool E base g i) a := by
      intro a
      rw [hP a,realize_addAt,mem_power hz a w]
      exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
    refine ⟨P,(realize_filterStep _).mpr ⟨s,hs,hP'⟩,?_⟩
    intro Q hQ
    obtain ⟨t,ht,hQ⟩ := (realize_filterStep _).mp hQ
    have eq := he.1.1.1.2 i t s ht hs
    subst t
    exact hz.extensionality Q P (fun a => (hQ a).trans (hP' a).symm))
  have out (i P : M) (hi : E i α) (hP : Rel E f i P) : FilterStep E w base e i f P := by
    obtain ⟨g,hg,hstep⟩ := hf.2 i hi P hP
    obtain ⟨s,hs,hadd⟩ := (realize_filterStep _).mp hstep
    refine ⟨s,hs,?_⟩
    intro a
    have hp (x : M) : Pool E base g i x ↔ Pool E base f i x := by
      constructor
      · rintro (h | ⟨j,Q,hj,hjQ,hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j,Q,hj,((rel_of_isRestriction hz hg j Q).mp hjQ).1,hx⟩
      · rintro (h | ⟨j,Q,hj,hjQ,hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j,Q,hj,(rel_of_isRestriction hz hg j Q).mpr ⟨hjQ,hj⟩,hx⟩
    change ∀ a, E a P ↔ addSet E w s (Pool E base g i) a at hadd
    rw [show Pool E base g i = Pool E base f i from funext (fun x => propext (hp x))] at hadd
    exact hadd a
  have typed (i P : M) (hi : E i α) (hP : Rel E f i P) :
      ∀ a, E a P → Subset E a w := by
    obtain ⟨s,hs,h⟩ := out i P hi hP
    exact fun a ha => ((h a).mp ha).1
  have pools_typed (i a : M) (hi : E i α) (hpool : Pool E base f i a) : Subset E a w := by
    rcases hpool with h | ⟨j,P,hj,hjP,haP⟩
    · exact hbase.typed a h
    · exact typed j P (hα.1 i hi j hj) hjP a haP
  have grows (j i P Q : M) (hi : E i α) (hj : E j i) (hP : Rel E f j P) (hQ : Rel E f i Q) :
      Subset E P Q := by
    obtain ⟨s,hs,h⟩ := out i Q hi hQ
    exact fun a ha => (h a).mpr (add_extends (fun x => pools_typed i x hi) (Or.inr ⟨j,P,hj,hP,ha⟩))
  have keeps (i P : M) (hi : E i α) (hP : Rel E f i P) : Subset E base P := by
    obtain ⟨s,hs,h⟩ := out i P hi hP
    exact fun a ha => (h a).mpr (add_extends (fun x => pools_typed i x hi) (Or.inl ha))
  have inv : ∀ i, E i α → Realize E goodFilterAtIndex (extend i (extend f (extend w Fin.elim0))) := by
    apply transitive_bound_induction hz α (fun x y hx hy => hα.1 x hx y hy) goodFilterAtIndex
      (extend f (extend w Fin.elim0))
    intro i hi ih
    apply (realize_goodFilterAtIndex _).mpr
    intro P hP
    have hpool := pool_proper hz (isOrdinal_of_mem hα hi) hbase
      (fun j Q hj hQ => (realize_goodFilterAtIndex _).mp (ih j hj) Q hQ) hf.1.2.1
      (fun j Q hj hQ => keeps j Q (hα.1 i hi j hj) hQ)
      (fun j k Q S _ hk hjk hQ hS => grows j k Q S (hα.1 i hi k hk) hjk hQ hS)
    obtain ⟨s,hs,h⟩ := out i P hi hP
    have eq : (fun a => E a P) = addSet E w s (Pool E base f i) :=
      funext (fun a => propext (h a))
    rw [eq]
    exact proper_add hz hpool
  have vals (i P : M) (hi : E i α) (hP : Rel E f i P) : Proper E w (fun a => E a P) :=
    (realize_goodFilterAtIndex _).mp (inv i hi) P hP
  obtain ⟨U,hU⟩ := hz.separation 3 (poolAt 1 2 3 0)
    (extend base (extend f (extend α Fin.elim0))) (power hz w)
  have final := pool_proper hz hα hbase vals hf.1.2.1 keeps
    (fun j k P Q _ hk hjk hP hQ => grows j k P Q hk hjk hP hQ)
  have hU' (a : M) : E a U ↔ Pool E base f α a := by
    rw [hU a,realize_poolAt,mem_power hz a w]
    exact ⟨And.right,fun h => ⟨final.typed a h,h⟩⟩
  have hproper : Proper E w (fun a => E a U) := by
    rw [show (fun a => E a U) = Pool E base f α from funext (fun a => propext (hU' a))]
    exact final
  refine ⟨U,hproper,fun a ha => (hU' a).mpr (Or.inl ha),?_⟩
  intro s hs
  obtain ⟨i,hi⟩ := he.2 s ((mem_power hz s w).mpr hs)
  have hiα := (rel_typed hz he.1.1.1.1 hi).1
  obtain ⟨P,hP⟩ := hf.1.2.2 i hiα
  obtain ⟨t,ht,h⟩ := out i P hiα hP
  have eq := he.1.1.1.2 i t s ht hi
  subst t
  have hpool := pool_proper hz (isOrdinal_of_mem hα hiα) hbase
    (fun j Q hj hQ => vals j Q (hα.1 i hiα j hj) hQ) hf.1.2.1
    (fun j Q hj hQ => keeps j Q (hα.1 i hiα j hj) hQ)
    (fun j k Q S _ hk hjk hQ hS => grows j k Q S (hα.1 i hiα k hk) hjk hQ hS)
  have incl (a : M) (ha : addSet E w s (Pool E base f i) a) : E a U :=
    (hU' a).mpr (Or.inr ⟨i,P,hiα,hP,(h a).mpr ha⟩)
  rcases add_decides hz hpool hs with h|⟨b,h,hb⟩
  · exact Or.inl (incl s h)
  · exact Or.inr ⟨b,incl b h,hb⟩

theorem exists_free_ultrafilter (hz : ZFModel E) (hc : Choice E) :
    ∃ U, Free E (omega hz) U := by
  obtain ⟨base,hbase⟩ := exists_tail_filter hz
  obtain ⟨U,hU,hsub,hdec⟩ := extend_to_ultrafilter hz hc (tail_proper hz hbase)
  exact ⟨U,hU,hdec,fun a ha ht => hsub a ((hbase a).mpr ⟨ha,ht⟩)⟩

end Boffa.InternalFreeUltrafilter
