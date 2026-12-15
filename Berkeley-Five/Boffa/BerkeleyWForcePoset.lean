import Boffa.BerkeleyWForceSeq
/-! The single ground set of all conditions, including a greatest element.
Projection in the order is computed with internal finite sequences. -/
namespace Berkeley.WForce

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalFreeUltrafilter
  InternalOrdinals InternalFunctionUpdates InternalFunctionRestrictions InternalHistoryInvariant
  InternalRelationOperations GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}


noncomputable def code (hz : ZFModel E) (a t T : M) : M :=
  orderedPair hz a (orderedPair hz t T)

theorem code_eq (hz : ZFModel E) (a t T b s S : M) :
    code hz a t T = code hz b s S ↔ a = b ∧ t = s ∧ T = S := by
  simp only [code,orderedPair_eq_iff]

theorem code_ne (hz : ZFModel E) (a t T : M) : code hz a t T ≠ empty hz := by
  intro h
  have h' : E (singleton hz a) (code hz a t T) := (mem_orderedPair hz _ _ _).mpr (Or.inl rfl)
  exact mem_empty hz _ (h ▸ h')

def codeAt {k} (p a t T : Fin k) : Formula k :=
  .exists_ (.and (orderedPairAt 0 t.succ T.succ) (orderedPairAt p.succ a.succ 0))

theorem realize_codeAt (hz : ZFModel E) {k} (p a t T : Fin k) (e : Fin k → M) :
    Realize E (codeAt p a t T) e ↔ e p = code hz (e a) (e t) (e T) := by
  simp only [codeAt,realize_exists,realize_and,realize_orderedPairAt,isOrderedPair_iff hz]
  change (∃ x, x = orderedPair hz (e t) (e T) ∧ e p = orderedPair hz (e a) x) ↔ _
  exact ⟨fun ⟨_,h,h'⟩ => h'.trans (congrArg (orderedPair hz (e a)) h),fun h => ⟨_,rfl,h⟩⟩

def sequencesAt {k} (K S : Fin k) : Formula k :=
  .all (.iff (.member 0 S.succ) (finiteSequenceFormula.rename (binaryVars 0 K.succ)))

theorem realize_sequencesAt (hz : ZFModel E) {k} (K S : Fin k) (e : Fin k → M) :
    Realize E (sequencesAt K S) e ↔ e S = finiteSequences hz (e K) := by
  simp only [sequencesAt,Realize,realize_iff,realize_rename,realize_finiteSequenceFormula]
  change (∀ x, E x (e S) ↔ IsFiniteSequence E x (e K)) ↔ _
  simp only [← mem_finiteSequences hz]
  exact ⟨hz.extensionality _ _,fun h x => by rw [h]⟩

namespace Diagram
variable {hz : ZFModel E} (d : Diagram hz)

noncomputable abbrev Tree (a t T : M) :=
  IsTree E (d.K a) (d.U a) (finiteSequences hz (d.K a)) t T

private def condAt : Formula 4 :=
  .exists_ (.exists_ (.exists_ (.and (codeAt 3 2 1 0) (.and (.member 2 4)
    (.exists_ (.exists_ (.exists_ (.and (relAt 8 5 2) (.and (relAt 9 5 1)
      (.and (sequencesAt 2 0) (treeAt 2 1 0 4 3)))))))))))

private theorem cond_spec (p : M) :
    Realize E condAt (extend p (extend d.O (params2 d.KC d.UC))) ↔
      ∃ a t T, p = code hz a t T ∧ E a d.O ∧ d.Tree a t T := by
  simp only [condAt,realize_exists,realize_and,realize_codeAt hz,Realize,realize_relAt,
    realize_sequencesAt hz,realize_treeAt]
  change (∃ a t T, p = code hz a t T ∧ E a d.O ∧ ∃ K U S,
    Rel E d.KC a K ∧ Rel E d.UC a U ∧ S = finiteSequences hz K ∧ IsTree E K U S t T) ↔ _
  constructor
  · rintro ⟨a,t,T,rfl,ha,K,U,S,hK,hU,rfl,hT⟩
    rw [(d.baseK a ha _).mp hK,(d.baseU a ha _).mp hU] at hT
    exact ⟨a,t,T,rfl,ha,hT⟩
  · rintro ⟨a,t,T,rfl,ha,hT⟩
    exact ⟨a,t,T,rfl,ha,_,_,_,(d.baseK a ha _).mpr rfl,(d.baseU a ha _).mpr rfl,rfl,hT⟩

private theorem carrier_exists :
    ∃ P, ∀ p, E p P ↔ p = empty hz ∨ ∃ a t T, p = code hz a t T ∧ E a d.O ∧ d.Tree a t T := by
  let V := union hz (union hz (union hz d.KC))
  let S := finiteSequences hz V
  let B := product hz d.O (product hz S (power hz S))
  obtain ⟨P,hP⟩ := hz.separation 3 condAt (extend d.O (params2 d.KC d.UC)) B
  refine ⟨InternalSets.insert hz (empty hz) P,?_⟩
  intro p
  rw [mem_insert hz,hP,d.cond_spec]
  refine or_congr_right ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨a,t,T,rfl,ha,hT⟩ := h
  have hKV : Subset E (d.K a) V := by
    intro x hx
    exact (mem_union hz _ _).mpr ⟨d.K a,(mem_union hz _ _).mpr ⟨pair hz a (d.K a),
      (mem_union hz _ _).mpr ⟨orderedPair hz a (d.K a),
      (rel_iff_mem_orderedPair hz _ _ _).mp ((d.baseK a ha _).mpr rfl),
      (mem_orderedPair hz _ _ _).mpr (Or.inr rfl)⟩,(mem_pair hz _ _ _).mpr (Or.inr rfl)⟩,hx⟩
  have hTS : Subset E T S := by
    intro x hx
    obtain ⟨n,hn,hf⟩ := seq_of_mem hz hT hx
    exact (mem_finiteSequences hz _ _).mpr
      ⟨n,hn,partialFunction_mono hf.1 (fun _ h => h) hKV,hf.2⟩
  exact (mem_product hz _ _ _).mpr ⟨a,ha,_,(mem_product hz _ _ _).mpr
    ⟨t,hTS t hT.stem,T,(mem_power hz _ _).mpr hTS,rfl⟩,rfl⟩

def Ext (a t T b s S : M) : Prop :=
  d.sub a b ∧ (∃ u, E u S ∧ SeqMap E (d.f a b) t u ∧ Subset E s u) ∧
  ∀ x, E x T → ∃ y, E y S ∧ SeqMap E (d.f a b) x y

def Below (p q : M) : Prop := q = empty hz ∨
  ∃ a t T b s S, p = code hz a t T ∧ q = code hz b s S ∧ d.Ext a t T b s S

theorem ext_refl {a t T : M} (ha : E a d.O) (hT : d.Tree a t T) : d.Ext a t T a t T :=
  ⟨d.subRefl _ ha,⟨t,hT.stem,SeqMap.identity hz (seq_of_mem hz hT hT.stem) (d.id _ ha),
    fun _ h => h⟩,fun x hx => ⟨x,hx,SeqMap.identity hz (seq_of_mem hz hT hx) (d.id _ ha)⟩⟩

theorem ext_trans {a t T b s S c u R : M} (ha : E a d.O) (hb : E b d.O) (hc : E c d.O)
    (hR : d.Tree c u R) (hab : d.Ext a t T b s S) (hbc : d.Ext b s S c u R) :
    d.Ext a t T c u R := by
  obtain ⟨hab,⟨x,hx,hx',hsx⟩,hTS⟩ := hab
  obtain ⟨hbc,⟨y,hy,hy',huy⟩,hSR⟩ := hbc
  have hcomp := d.comp a b c ha hb hc hab hbc
  obtain ⟨z,hz',hzx⟩ := hSR x hx
  refine ⟨d.subTrans _ _ _ ha hb hc hab hbc,⟨z,hz',hx'.comp hz hzx hcomp,?_⟩,?_⟩
  · have h := hy'.mono hz (d.project _ _ hb hc hbc).fn hzx (seq_of_mem hz hR hy) hsx
    exact fun i hi => h i (huy i hi)
  · intro i hi
    obtain ⟨j,hj,hij⟩ := hTS i hi
    obtain ⟨k,hk,hjk⟩ := hSR j hj
    exact ⟨k,hk,hij.comp hz hjk hcomp⟩

private theorem decode {a t T : M}
    (h : code hz a t T = empty hz ∨
      ∃ b s S, code hz a t T = code hz b s S ∧ E b d.O ∧ d.Tree b s S) :
    E a d.O ∧ d.Tree a t T := by
  rcases h with h | ⟨b,s,S,h,h'⟩
  · exact (code_ne hz _ _ _ h).elim
  · obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp h
    exact h'

noncomputable def poset : Poset E where
  carrier := d.carrier_exists.choose
  below := d.Below
  refl := by
    intro p hp
    rcases (d.carrier_exists.choose_spec p).mp hp with h | ⟨a,t,T,rfl,ha,hT⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,t,T,a,t,T,rfl,rfl,d.ext_refl ha hT⟩
  trans := by
    intro p q r hp hq hr hpq hqr
    rcases hqr with h | ⟨b,s,S,c,u,R,rfl,rfl,hbc⟩
    · exact Or.inl h
    rcases hpq with h | ⟨a,t,T,b',s',S',rfl,h,hab⟩
    · exact (code_ne hz _ _ _ h).elim
    obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp h
    obtain ⟨hc,hR⟩ := d.decode ((d.carrier_exists.choose_spec _).mp hr)
    exact Or.inr ⟨_,_,_,_,_,_,rfl,rfl,d.ext_trans
      (d.decode ((d.carrier_exists.choose_spec _).mp hp)).1
      (d.decode ((d.carrier_exists.choose_spec _).mp hq)).1 hc hR hab hbc⟩

theorem mem_poset (p : M) : E p d.poset.carrier ↔
    p = empty hz ∨ ∃ a t T, p = code hz a t T ∧ E a d.O ∧ d.Tree a t T :=
  d.carrier_exists.choose_spec p

theorem mem_code (a t T : M) :
    E (code hz a t T) d.poset.carrier ↔ E a d.O ∧ d.Tree a t T :=
  (d.mem_poset _).trans ⟨d.decode,fun h => Or.inr ⟨a,t,T,rfl,h⟩⟩

theorem below_code (a t T b s S : M) :
    d.poset.below (code hz a t T) (code hz b s S) ↔ d.Ext a t T b s S := by
  constructor
  · rintro (h | ⟨a',t',T',b',s',S',hp,hq,h⟩)
    · exact (code_ne hz _ _ _ h).elim
    obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp hp
    obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp hq
    exact h
  · exact fun h => Or.inr ⟨_,_,_,_,_,_,rfl,rfl,h⟩

noncomputable def top : Condition d.poset := ⟨empty hz,(d.mem_poset _).mpr (Or.inl rfl)⟩

theorem top_greatest (p : Condition d.poset) : p ≤ d.top := Or.inl rfl

theorem empty_below (p : M) : d.poset.below (empty hz) p ↔ p = empty hz :=
  ⟨fun h => h.elim (fun h => h) (fun ⟨_,_,_,_,_,_,he,_⟩ => (code_ne hz _ _ _ he.symm).elim),Or.inl⟩

end Diagram
end Berkeley.WForce
