import Boffa.InternalTupleDomains
import Boffa.InitialEmbeddingNaturals

namespace Boffa.InternalHierarchyTuples

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalFunctionRestrictions InternalFunctionUpdates InternalConstructibleClass InternalHierarchyZF
  InternalTupleDomains

universe u
variable {M : Type u} {E : M → M → Prop}

def closedAtLengthFormula : Formula 3 :=
  .all ((functionFormula.rename (ternaryVars 0 1 2)).implies (inHierarchyAt 3 0))

theorem realize_closedAtLength (env : Fin 3 → M) :
    Realize E closedAtLengthFormula env ↔
      ∀ f, IsFunction E f (env 0) (env 1) → InHierarchy E (env 2) f := by
  simp only [closedAtLengthFormula,Realize,realize_rename,realize_functionFormula,realize_inHierarchyAt]
  rfl

theorem tuple_inHierarchy (hz : ZFModel E) {A U f : M}
    (hU : InHierarchy E A U) (hf : IsFiniteSequence E f U) : InHierarchy E A f := by
  obtain ⟨n,hn,hfn⟩ := (finiteSequence_iff hz f U).mp hf
  let env : Fin 2 → M := extend U (extend A Fin.elim0)
  have closed : ∀ k, E k (omega hz) → Realize E closedAtLengthFormula (extend k env) := by
    apply omega_induction hz closedAtLengthFormula env
    · apply (realize_closedAtLength _).mpr
      intro f hf
      have eq : f = empty hz := empty_unique hz (fun z hz' => by
        obtain ⟨i,hi,_,_,_⟩ := hf.1.1 z hz'
        exact mem_empty hz i hi)
      exact eq.symm ▸ InternalConstructibleClass.empty_mem hz A
    · intro k hk ih
      apply (realize_closedAtLength _).mpr
      intro f hf
      have hrestr := restrict_function hz hf
        (show Subset E k (succ hz k) from fun i hi => (mem_succ hz i k).mpr (Or.inl hi))
      have hp := (realize_closedAtLength _).mp ih _ hrestr
      obtain ⟨x,hx⟩ := hf.2 k ((mem_succ hz k k).mpr (Or.inr rfl))
      have hxa := mem_of_mem hz hU (rel_typed hz hf.1.1 hx).2
      have hka := contains_ordinals hz A k (natural_isOrdinal hz hk)
      let ki : Inner E A := ⟨k,hka⟩
      let xi : Inner E A := ⟨x,hxa⟩
      have hp' : InHierarchy E A (orderedPair hz k x) := by
        have e := (hierarchyInclusion hz A).map_orderedPair (zfModel hz A) hz ki xi
        exact e ▸ (orderedPair (zfModel hz A) ki xi).property
      have hs : InHierarchy E A (singleton hz (orderedPair hz k x)) :=
        pair_mem_class hz A ⟨_,hp'⟩ ⟨_,hp'⟩
      have hpair := pair_mem_class hz A ⟨restrict hz f k,hp⟩ ⟨_,hs⟩
      have hup : InHierarchy E A (update hz (restrict hz f k) k x) :=
        union_mem_class hz A ⟨_,hpair⟩
      exact (function_eq_update_restrict hz hf hx).symm ▸ hup
  exact (realize_closedAtLength _).mp (closed n hn) _ hfn

theorem tuples_eq (hz : ZFModel E) (A : M) (U : Inner E A) :
    (finiteSequences (zfModel hz A) U).val = finiteSequences hz U.val := by
  let J := hierarchyInclusion hz A
  let hJ := zfModel hz A
  apply hz.extensionality
  intro x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := J.members (finiteSequences hJ U) x hx
    exact (mem_finiteSequences hz U.val b.val).mpr
      ((J.finiteSequence_iff hJ hz b U).mpr ((mem_finiteSequences hJ U b).mp hb))
  · intro hx
    have hxseq := (mem_finiteSequences hz U.val x).mp hx
    let b : Inner E A := ⟨x,tuple_inHierarchy hz U.property hxseq⟩
    exact (mem_finiteSequences hJ U b).mpr ((J.finiteSequence_iff hJ hz b U).mp hxseq)

end Boffa.InternalHierarchyTuples
