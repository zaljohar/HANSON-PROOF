import Boffa.InternalTreeNameForcing

/-! Construction of the actual name for the union of generic stems. -/
namespace Boffa.InternalTreeBranch

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalFiniteSequences InternalFreeUltrafilter InternalUltrafilterTrees InternalTreeNameForcing
  InternalSetNames InternalCheckNames InternalCheckTransport InternalNameInterpretation
  GroundPoset GenericQuotient ForcingSemantics

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E) {U : M} (hU : Free E (omega hz) U)

local notation "w" => omega hz
local notation "P" => InternalTreeNameForcing.forcing hz U
local notation "topP" => InternalTreeNameForcing.top hz U hU
local notation "F" => InternalTreeNameForcing.atomic hz U

def StemPair (E : M → M → Prop) (q b : M) : Prop :=
  ∃ s T, IsOrderedPair E q s T ∧ E b s

def stemPairAt {n} (q b : Fin n) : Formula n :=
  ((orderedPairAt q.succ.succ 1 0).and (Formula.member b.succ.succ 1)).exists_.exists_

theorem realize_stemPairAt {n} (q b : Fin n) (env : Fin n → M) :
    Realize E (stemPairAt q b) env ↔ StemPair E (env q) (env b) := by
  simp only [stemPairAt,StemPair,realize_exists,realize_and,realize_orderedPairAt,Realize]
  rfl

def branchEntryFormula : Formula 3 :=
  ((InternalCheckNames.checkFormula.rename (ternaryVars 0 1 3)).and (stemPairAt 2 0)).exists_

theorem realize_branchEntry (a p t : M) :
    Realize E branchEntryFormula (extend a (extend p (extend t Fin.elim0))) ↔
      ∃ b, a = check hz t b ∧ StemPair E p b := by
  simp only [branchEntryFormula,realize_exists,realize_and,realize_rename,
    InternalCheckNames.realize_checkFormula,realize_stemPairAt]
  have ev (b : M) :
      (fun i => extend b (extend a (extend p (extend t Fin.elim0))) (ternaryVars 0 1 3 i))
        = extend b (extend a (extend t Fin.elim0)) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    exact Fin.cases rfl (fun l => Fin.elim0 l) k
  simp only [ev,isCheck_iff_eq hz]
  rfl

theorem exists_branchName : ∃ b : Name E (P).carrier,
    ∀ a p, Rel E b.val a p ↔ E p (P).carrier ∧
      ∃ x, E x (product hz w w) ∧ a = check hz (topP).val x ∧ StemPair E p x := by
  let D := InternalTransitiveClosure.transitiveClosure hz (product hz w w)
  have hD := InternalTransitiveClosure.transitiveClosure_transitive hz (product hz w w)
  have hprod : Subset E (product hz w w) D :=
    InternalTransitiveClosure.subset_transitiveClosure hz (product hz w w)
  obtain ⟨f,hf,_⟩ := exists_unique_assignment hz (topP).val hD
  let A := fullRange hz hf.1
  let b := graph hz branchEntryFormula (extend (topP).val Fin.elim0) A (P).carrier
  have hA (a : M) : E a A ↔ ∃ x, E x D ∧ a = check hz (topP).val x := by
    rw [isRange_fullRange hz hf.1 a]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,functionOn_typed hz hf.1 hx,assignment_value_eq_check hz hD hf hx⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := hf.1.2.2 x hx
      exact ⟨x,(assignment_value_eq_check hz hD hf hy) ▸ hy⟩
  have hb₁ : IsName E (P).carrier b :=
    name_of_relation_to_names hz (fun a ha => by
      obtain ⟨x,_,rfl⟩ := (hA a).mp ha
      exact check_isName hz (topP).property x) (graph_relation hz _ _ _ _)
  refine ⟨⟨b,hb₁⟩,?_⟩
  intro a p
  rw [show (⟨b,hb₁⟩ : Name E (P).carrier).val = b from rfl,rel_graph hz,realize_branchEntry hz]
  constructor
  · rintro ⟨_,hp,x,er,hsp⟩
    obtain ⟨s,T,hpair,hsx⟩ := hsp
    obtain ⟨s',T',hpair',ht⟩ := (condition_spec hz U p).mp hp
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz s T s' T').mp
      (((isOrderedPair_iff hz _ _ _).mp hpair).symm.trans ((isOrderedPair_iff hz _ _ _).mp hpair'))
    obtain ⟨n,hn,hs⟩ := (finiteSequence_iff hz s w).mp ((mem_nodes hz w s).mp (ht.typed _ ht.stem)).1
    have hrel : IsRelation E s w w := relation_mono hs.1.1
      (fun x hx => omega_transitive hz n hn x hx) (fun _ h => h)
    exact ⟨hp,x,(relation_iff_subset_product hz s w w).mp hrel x hsx,er,s,T,hpair,hsx⟩
  · rintro ⟨hp,x,hx,er,hsp⟩
    exact ⟨(hA a).mpr ⟨x,hprod x hx,er⟩,hp,x,er,hsp⟩


open InternalHistoryInvariant InternalTreePureDecision

def HasValue (E : M → M → Prop) (i p : M) : Prop :=
  ∃ s T x, IsOrderedPair E p s T ∧ Rel E s i x

def hasValueAt {n} (i p : Fin n) : Formula n :=
  ((orderedPairAt p.succ.succ.succ 2 1).and (relAt 2 i.succ.succ.succ 0)).exists_.exists_.exists_

theorem realize_hasValueAt {n} (i p : Fin n) (env : Fin n → M) :
    Realize E (hasValueAt i p) env ↔ HasValue E (env i) (env p) := by
  simp only [hasValueAt,HasValue,realize_exists,realize_and,realize_orderedPairAt,realize_relAt]
  rfl

include hU in
theorem extend_one {t T : M} (hT : IsTree E w U (nodes hz w) t T) :
    ∃ a s Q, IsTree E w U (nodes hz w) s Q ∧ Stronger E s Q t T ∧ Append E t a s := by
  obtain ⟨A,hAU,hA⟩ := hT.splits t hT.stem (fun _ h => h)
  obtain ⟨a,ha⟩ := hU.proper.nonempty A hAU
  obtain ⟨_,s,hsT,hs⟩ := (hA a).mp ha
  have hts := InternalTreeGrafting.append_subset hs
  obtain ⟨Q,hQ,hQ'⟩ := exists_cone hz hT hsT hts (fun x hx => ((mem_nodes hz w x).mp hx).1)
  exact ⟨a,s,Q,hQ,⟨hts,fun x hx => ((hQ' x).mp hx).1⟩,hs⟩

def canReachFormula : Formula 3 :=
  .all ((Formula.member 0 2).implies
    (((Formula.member 0 3).and ((relAt 4 0 1).and (hasValueAt 2 0))).exists_))

theorem realize_canReach (env : Fin 3 → M) :
    Realize E canReachFormula env ↔ ∀ p, E p (env 1) →
      ∃ q, E q (env 1) ∧ Rel E (env 2) q p ∧ HasValue E (env 0) q := by
  simp only [canReachFormula,Realize,realize_exists,realize_and,realize_relAt,realize_hasValueAt]
  rfl

include hU in
theorem branch_value_dense (i : M) (hi : E i w) :
    Dense (fun p : Condition P => HasValue E i p.val) := by
  let env : Fin 2 → M := extend (P).carrier (extend (orderGraph hz U) Fin.elim0)
  have reach (i : M) : Realize E canReachFormula (extend i env) ↔
      Dense (fun p : Condition P => HasValue E i p.val) := by
    rw [realize_canReach]
    constructor
    · intro h p
      obtain ⟨q,hq,hqp,h⟩ := h p.val p.property
      exact ⟨⟨q,hq⟩,(order_spec hz U ⟨q,hq⟩ p).mp hqp,h⟩
    · intro h p hp
      obtain ⟨q,hqp,hq⟩ := h ⟨p,hp⟩
      exact ⟨q.val,q.property,(order_spec hz U q ⟨p,hp⟩).mpr hqp,hq⟩
  have single (p : Condition P) (i : M)
      (growth : ∀ t T, IsOrderedPair E p.val t T → ∀ n,
        IsFunction E t n w → E i n ∨ n = i) :
      ∃ q, q ≤ p ∧ HasValue E i q.val := by
    obtain ⟨t,T,hT,rfl⟩ := read_condition hz U p
    have hpair := (isOrderedPair_iff hz (orderedPair hz t T) t T).mpr rfl
    obtain ⟨n,hn,hf⟩ := (finiteSequence_iff hz t w).mp ((mem_nodes hz _ _).mp (hT.typed _ hT.stem)).1
    rcases growth _ _ hpair n hf with hin | eq
    · obtain ⟨x,hx⟩ := hf.2 i hin
      exact ⟨ofTree hz U hT,le_rfl,t,T,x,hpair,hx⟩
    · obtain ⟨a,s,Q,hQ,hsub,hs⟩ := extend_one hz hU hT
      have hpair' := (isOrderedPair_iff hz (orderedPair hz s Q) s Q).mpr rfl
      have hrel : Rel E s n a := by
        rw [(append_iff_update hz (function_domain hz hf)).mp hs]
        exact InternalFunctionUpdates.rel_update_at hz t n a
      exact ⟨ofTree hz U hQ,(le_ofTree hz U hT hQ).mpr hsub,s,Q,a,hpair',eq ▸ hrel⟩
  have hall : ∀ i, E i w → Realize E canReachFormula (extend i env) := by
    apply omega_induction hz canReachFormula env
    · apply (reach _).mpr
      intro p
      apply single p (empty hz)
      intro t T h n hn
      have ht := (condition_spec hz U p.val).mp p.property
      obtain ⟨t',T',hp,ht'⟩ := ht
      obtain ⟨et,rfl⟩ := (orderedPair_eq_iff hz t' T' t T).mp
        (((isOrderedPair_iff hz _ _ _).mp hp).symm.trans ((isOrderedPair_iff hz _ _ _).mp h))
      have hnat : E n w := by
        obtain ⟨m,hm,hf⟩ := (finiteSequence_iff hz t' w).mp ((mem_nodes hz _ _).mp (ht'.typed _ ht'.stem)).1
        exact (domain_unique hz (function_domain hz hf) (function_domain hz (et.symm ▸ hn))) ▸ hm
      rcases ordinal_trichotomy hz (isOrdinal_empty hz) (natural_isOrdinal hz hnat) with h|h|h
      · exact Or.inl h
      · exact Or.inr h.symm
      · exact False.elim (mem_empty hz n h)
    · intro i hi ih
      apply (reach _).mpr
      intro p
      obtain ⟨q,hqp,s,T,x,hq,hxi⟩ := (reach i).mp ih p
      obtain ⟨r,hrq,hr⟩ := single q (succ hz i) (by
        intro t Q hp n hn
        have et := ((orderedPair_eq_iff hz s T t Q).mp
          (((isOrderedPair_iff hz _ _ _).mp hq).symm.trans ((isOrderedPair_iff hz _ _ _).mp hp))).1
        have hin := (rel_typed hz hn.1.1 (et ▸ hxi)).1
        have hc := (condition_spec hz U q.val).mp q.property
        obtain ⟨t',Q',hq',hQ'⟩ := hc
        have e := ((orderedPair_eq_iff hz t' Q' t Q).mp
          (((isOrderedPair_iff hz _ _ _).mp hq').symm.trans ((isOrderedPair_iff hz _ _ _).mp hp))).1
        obtain ⟨m,hm,hf⟩ := (finiteSequence_iff hz t' w).mp ((mem_nodes hz _ _).mp (hQ'.typed _ hQ'.stem)).1
        have en := domain_unique hz (function_domain hz hf) (function_domain hz (e.symm ▸ hn))
        have hnat : E n w := en ▸ hm
        have ho := natural_isOrdinal hz hnat
        have hs : Subset E (succ hz i) n := by
          intro z hz'
          rcases (mem_succ hz z i).mp hz' with h | rfl
          · exact ho.1 i hin z h
          · exact hin
        rcases ordinal_subset_initial hz (natural_isOrdinal hz (succ_mem_omega hz hi)) ho hs with e|h
        · exact Or.inr e.symm
        · exact Or.inl h)
      exact ⟨r,hrq.trans hqp,hr⟩
  exact (reach i).mp (hall i hi)

end Boffa.InternalTreeBranch
