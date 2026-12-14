import Boffa.InternalCopiedRecordDecoder
import Boffa.ManuscriptAssembly

namespace Boffa.ManuscriptAssembly

open MembershipLanguage MembershipUltraproduct InternalSets InternalOmega
  InternalFunctionFormulas InternalChoice InternalVertexStage InternalSequenceOrder
  InternalCopiedNeighborhoodCode InternalCopiedRecordDecoder InternalTupleDomains
  InternalNoNewSubsets InternalConstructibleClass InternalHierarchyZF InternalCopiedGraph InternalGenericInvariance
  SequenceCompactness

/-- The entire graph, forcing, finite-support and Scott-cardinal construction
from the one same-type sequence/tail pair of manuscript Lemma 1. -/
theorem shift_from_same_type_tail {W : Type} [Countable W] {E : W → W → Prop}
    (hz : ZFModel E) (hc : Choice E) {s t : W}
    (hs : IsFunction E s (omega hz) (omega hz)) (hsi : Increasing E s)
    (ht : IsFunction E t (omega hz) (omega hz)) (hst : Tail E hz s t)
    (same : Same E (fun _ : Fin 1 => s) (fun _ => t)) : BoffaTheory.ConBoffa := by
  obtain ⟨I,R,T,C,data,unique,hI,hT⟩ := has_graph_data hz
  have hd (v : Fin 4 → W) : Realize E graphDefinition v ↔ v = canonicalGraphEnv I R T C := by
    rw [graphDefinition_spec]
    constructor
    · intro hv
      obtain ⟨eI,eR,eT,eC⟩ := unique _ _ _ _ hv
      funext i
      refine Fin.cases eI (fun j => ?_) i
      refine Fin.cases eR (fun k => ?_) j
      refine Fin.cases eT (fun l => ?_) k
      exact Fin.cases eC (fun i => Fin.elim0 i) l
    · intro he
      rw [he]
      exact data
  obtain ⟨G,hG⟩ := InternalManuscriptDecisions.exists_generic hz hc I
  have hs' := old_sequence_inHierarchy hz hc I R T C G hG data hs hsi
  have ht' := old_sequence_inHierarchy hz hc I R T C G hG data ht (tail_increasing hz ht hst hsi)
  let X := tuplesOf hz hc I R T C G hG ⟨embedding hz hc I G hG s,hs'⟩
  let Y := tuplesOf hz hc I R T C G hG ⟨embedding hz hc I G hG t,ht'⟩
  have hx := (tuplesOf_def hz hc I R T C G hG ⟨embedding hz hc I G hG s,hs'⟩ X).mpr rfl
  have hy (z : Inner _ (copiedGraph hz hc I G hG R T C)) := tuplesOf_def hz hc I R T C G hG ⟨embedding hz hc I G hG t,ht'⟩ z
  obtain ⟨f,hf⟩ := exists_inner_injection hz hc I R T C G hG data hs hsi ht hst hs' ht'
  obtain ⟨g,hg,honto⟩ := exists_inner_surjection hz hc I R T C G hG data hI hT hs hsi ht hst hs' ht'
  exact relative_target_from_codes hz hc I R T C G hG hT.1.1 graphDefinition hd hs' ht' same
    tupleDomainFormula (X := X) (Y := Y) (f := f) (g := g) hx hy hf hg honto

/-- The remaining forcing hypothesis is exactly the finite agreement in
Lemma 1. Both internal coding maps and the automorphism assembly are supplied. -/
theorem conBoffa_of_finite_tail_agreement (h : FiniteAgreement.{0} tailPair) :
    BoffaTheory.ConBoffa := by
  obtain ⟨W,hW,E,s,t,hz,hc,hs,ht,hi,hst,htype⟩ := sequence_of_finite h
  letI : Countable W := hW
  exact shift_from_same_type_tail hz hc hs hi ht (fun i y hi => hst i hi y) htype

end Boffa.ManuscriptAssembly
