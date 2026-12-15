import Boffa.BerkeleyWForceGraph
import Boffa.BerkeleyWForceTree
import Boffa.BerkeleyWGroupMerge

/-! Coordinate restriction and extension. The lifts of a stem of length n exist
by induction on the model's ω, without a choice function on the entire alphabet. -/
namespace Berkeley.WForce

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalFreeUltrafilter
  InternalOrdinals InternalFunctionUpdates InternalFunctionRestrictions InternalHistoryInvariant
  InternalRelationOperations GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}

open WMarginal WMarginal.Orders

variable (hz : ZFModel E) {K L U V f s : M}

private def liftAt : Formula 4 :=
  .all (.implies (functionFormula.rename (ternaryVars 0 1 3))
    (.exists_ (.and (functionFormula.rename (ternaryVars 0 2 3)) (seqMapAt 5 0 1))))

private theorem liftAt_spec (n K L f : M) :
    Realize E liftAt (extend n (extend K (params2 L f))) ↔
      ∀ s, IsFunction E s n L → ∃ t, IsFunction E t n K ∧ SeqMap E f t s := by
  simp only [liftAt,Realize,realize_rename,realize_functionFormula,realize_exists,realize_and,realize_seqMapAt]
  rfl

include hz in
theorem lift_seq (hf : Map E K U L V f) (hs : IsFiniteSequence E s L) :
    ∃ t, IsFiniteSequence E t K ∧ SeqMap E f t s := by
  have h : ∀ n, E n (omega hz) → Realize E liftAt (extend n (extend K (params2 L f))) := by
    apply omega_induction hz liftAt (extend K (params2 L f))
    · apply (liftAt_spec _ _ _ _).mpr
      intro u hu
      exact ⟨_,isFunction_empty hz K,_,isDomain_empty hz,function_domain hz hu,
        fun i x _ hi => (not_rel_empty hz i x hi).elim⟩
    · intro n _ ih
      apply (liftAt_spec _ _ _ _).mpr
      intro u hu
      obtain ⟨y,hy⟩ := hu.2 n ((mem_succ hz n n).mpr (Or.inr rfl))
      obtain ⟨x,hx⟩ := hf.onto y (rel_typed hz hu.1.1 hy).2
      have hr := restrict_function hz hu (show Subset E n (succ hz n) from
        fun i hi => (mem_succ hz i n).mpr (Or.inl hi))
      obtain ⟨t,ht,ht'⟩ := (liftAt_spec _ _ _ _).mp ih _ hr
      exact ⟨_,function_update_on_succ hz ht (rel_typed hz hf.fn.1.1 hx).1,
        ht'.append hz hx ((append_iff_update hz (function_domain hz ht)).mpr rfl)
          ((append_iff_update hz (function_domain hz hr)).mpr (function_eq_update_restrict hz hu hy))⟩
  obtain ⟨n,hn,hs⟩ := hs
  obtain ⟨t,ht,hm⟩ := (liftAt_spec _ _ _ _).mp (h n ((mem_omega hz _).mpr hn)) _ hs
  exact ⟨_,⟨n,hn,ht⟩,hm⟩

namespace Diagram
variable {hz : ZFModel E} (d : Diagram hz) {J B a b c t T s S : M}

structure Supported (B : M) : Prop where
  exists_order : ∃ a, E a d.O ∧ d.Dom a = B
  enlarge : ∀ a, E a d.O → ∃ b, E b d.O ∧ d.sub b a ∧ Subset E B (d.Dom b)
  restrict : ∀ a, E a d.O → Subset E B (d.Dom a) → ∃ b, E b d.O ∧ d.Dom b = B ∧ d.sub a b
  dom_sub : ∀ a b, E a d.O → E b d.O → d.sub a b → Subset E (d.Dom b) (d.Dom a)
  unique : ∀ a b c, E a d.O → E b d.O → E c d.O →
    d.Dom b = B → d.Dom c = B → d.sub a b → d.sub a c → b = c

theorem supported (o : Orders hz J d) (hb : Small hz J B) (hne : ∃ i, E i B) :
    d.Supported B := by
  refine ⟨o.exists_order hb hne,?_,fun _ ha hs => o.restrict ha hs hne,
    fun _ _ ha hb h => o.dom_sub ha hb h,?_⟩
  · intro a ha
    by_cases h : Subset E B (d.Dom a)
    · exact ⟨a,ha,d.subRefl _ ha,h⟩
    obtain ⟨b,hb',hbB⟩ := o.exists_order hb hne
    obtain ⟨Z,hZ⟩ := hz.separation 1 (.neg (.member 0 1)) (extend (d.Dom a) Fin.elim0) B
    have hz' (i : M) : E i Z ↔ E i B ∧ ¬ E i (d.Dom a) := hZ i
    have hzB : Subset E Z (d.Dom b) := fun i hi => hbB.symm ▸ ((hz' i).mp hi).1
    have hne' : ∃ i, E i Z := by
      by_contra hn
      exact h (fun i hi => Classical.byContradiction fun he => hn ⟨i,(hz' i).mpr ⟨hi,he⟩⟩)
    obtain ⟨c,hc,hcZ,_⟩ := o.restrict hb' hzB hne'
    obtain ⟨u,hu,he,hua,_⟩ := o.merge ha hc
      (fun i _ hi hi' _ _ => (((hz' i).mp (hcZ ▸ hi')).2 hi).elim)
    refine ⟨u,hu,hua,?_⟩
    rw [he,hcZ]
    intro i hi
    apply (mem_binaryUnion hz _ _ _).mpr
    exact or_iff_not_imp_left.mpr (fun h => (hz' i).mpr ⟨hi,h⟩)
  · intro a b c ha hb hc hbB hcB hab hac
    have hh (i j : M) (hi : E i B) (hj : E j B) : Before hz b i j ↔ Before hz c i j :=
      (o.before_sub ha hb hab (hbB.symm ▸ hi) (hbB.symm ▸ hj)).symm.trans
        (o.before_sub ha hc hac (hcB.symm ▸ hi) (hcB.symm ▸ hj))
    obtain ⟨X,r,rfl,hX⟩ := (o.code _).mp hb
    obtain ⟨Y,s,rfl,hY⟩ := (o.code _).mp hc
    rw [o.dom _ _ hX] at hbB
    rw [o.dom _ _ hY] at hcB
    subst X Y
    simp only [before_pair] at hh
    have eq : r = s := by
      apply graph_ext hz hX.2.2.1 hY.2.2.1
      intro i j
      exact ⟨fun h => (hh i j (rel_typed hz hX.2.2.1 h).1 (rel_typed hz hX.2.2.1 h).2).mp h,
        fun h => (hh i j (rel_typed hz hY.2.2.1 h).1 (rel_typed hz hY.2.2.1 h).2).mpr h⟩
    rw [eq]

theorem enlarge (ha : E a d.O) (hb : E b d.O) (hba : d.sub b a) (hT : d.Tree a t T) :
    ∃ s S, d.Tree b s S ∧ d.Ext b s S a t T := by
  have hf := d.project _ _ hb ha hba
  obtain ⟨s,hs,hm⟩ := lift_seq hz hf (seq_of_mem hz hT hT.stem)
  obtain ⟨S,hS,hS'⟩ := pull_tree hz (d.proper _ hb) hf hT hs hm
  exact ⟨s,S,hS,hba,⟨t,hT.stem,hm,fun _ h => h⟩,hS'⟩

theorem ext_self (ha : E a d.O) (hT : d.Tree a t T) (hS : d.Tree a s S) :
    d.Ext a t T a s S ↔ Subset E s t ∧ Subset E T S := by
  have ident (x : M) (hx : E x T) := SeqMap.identity hz (seq_of_mem hz hT hx) (d.id _ ha)
  constructor
  · rintro ⟨_,⟨u,hu,hm,hsu⟩,hTS⟩
    have hf := (d.project _ _ ha ha (d.subRefl _ ha)).fn
    have eq (x y : M) (hx : E x T) (hy : E y S) (h : SeqMap E (d.f a a) x y) : y = x :=
      h.unique hz hf (ident x hx) (seq_of_mem hz hS hy) (seq_of_mem hz hT hx)
    refine ⟨eq _ _ hT.stem hu hm ▸ hsu,?_⟩
    intro x hx
    obtain ⟨y,hy,h⟩ := hTS x hx
    exact eq _ _ hx hy h ▸ hy
  · exact fun ⟨hst,hTS⟩ => ⟨d.subRefl _ ha,⟨t,hTS _ hT.stem,ident _ hT.stem,hst⟩,
      fun x hx => ⟨x,hTS _ hx,ident _ hx⟩⟩

abbrev Local (B : M) := {p : Condition d.poset // ∃ a t T, p.val = code hz a t T ∧ d.Dom a = B}

def Active (B p : M) := ∃ a t T, p = code hz a t T ∧ Subset E B (d.Dom a)

end Diagram
end Berkeley.WForce
