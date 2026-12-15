import Boffa.BerkeleyWNamesMove
import Boffa.BerkeleyWNamesRows
import Boffa.BerkeleyWForceSupport

/-! §6. The actual trees give dense sets witnessing any prescribed row
length and disagreement of every two distinct coordinates. -/
namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalOrdinals
  InternalFunctionUpdates InternalFunctionRestrictions InternalHistoryInvariant
  InternalRelationOperations InternalTreeGrafting InternalTreePureDecision GroundPoset WForce

variable {M : Type} {E : M → M → Prop} {hz : ZFModel E} {w : Diagram hz}
  {I κ : M} (o : WMarginal.Orders hz (product hz I (omega hz)) w)
  (h : WMarginal.Properties hz κ w)

theorem decode_entry {p : Condition w.poset} {i n y : M} (he : Entry E p.val i n y) :
    ∃ a t T v, p.val = code hz a t T ∧ E a w.O ∧ w.Tree a t T ∧ Rel E t n v ∧ Rel E v i y := by
  rcases (w.mem_poset p.val).mp p.property with h | ⟨a,t,T,h,ha,hT⟩
  · exact (entry_empty hz _ _ _ (h ▸ he)).elim
  rw [h,WForce.code,entry_code] at he
  obtain ⟨v,hv,hy⟩ := he
  exact ⟨a,t,T,v,h,ha,hT,hv,hy⟩

include h in
theorem entry_typed (p : Condition w.poset) (i n y : M) (he : Entry E p.val i n y) :
    E n (omega hz) ∧ E y κ := by
  obtain ⟨a,t,T,v,_,ha,hT,hv,hy⟩ := decode_entry (p := p) he
  obtain ⟨m,hm,ht⟩ := (finiteSequence_iff hz _ _).mp (seq_of_mem hz hT hT.stem)
  obtain ⟨hn,hv'⟩ := rel_typed hz ht.1.1 hv
  have hf := (h.vector a ha v).mp hv'
  exact ⟨omega_transitive hz _ hm _ hn,(rel_typed hz hf.1.1 hy).2⟩

include h in
theorem entry_unique (p : Condition w.poset) (i n y z : M)
    (hy : Entry E p.val i n y) (hz' : Entry E p.val i n z) : y = z := by
  obtain ⟨a,t,T,v,ep,ha,hT,hv,hy'⟩ := decode_entry (p := p) hy
  rw [ep,WForce.code,entry_code] at hz'
  obtain ⟨v',hv',hzv⟩ := hz'
  obtain ⟨_,_,ht⟩ := seq_of_mem hz hT hT.stem
  obtain rfl := ht.1.2 _ _ _ hv hv'
  exact ((h.vector a ha v).mp (rel_typed hz ht.1.1 hv).2).1.2 _ _ _ hy' hzv

include h in
theorem entry_mono (p q : Condition w.poset) (hpq : q ≤ p) (i n y : M)
    (he : Entry E p.val i n y) : Entry E q.val i n y := by
  obtain ⟨a,t,T,v,ep,ha,_,hv,hy⟩ := decode_entry (p := p) he
  change w.poset.below q.val p.val at hpq
  rw [ep] at hpq
  rcases (w.mem_poset q.val).mp q.property with eq | ⟨b,s,S,eq,hb,_⟩
  · rw [eq,w.empty_below] at hpq
    exact (code_ne hz _ _ _ hpq).elim
  rw [eq,w.below_code] at hpq
  obtain ⟨hba,⟨u,_,hm,htu⟩,_⟩ := hpq
  obtain ⟨x,hx,hxv⟩ := hm.backward (rel_mono htu hv)
  obtain ⟨_,rfl⟩ := (h.proj _ _ hb ha hba _ _).mp hxv
  rw [eq,WForce.code,entry_code]
  exact ⟨x,hx,((rel_restrict hz _ _ _ _).mp hy).1⟩

include o in
theorem two_coords {i j : M} (hi : E i (product hz I (omega hz)))
    (hj : E j (product hz I (omega hz))) (p : Condition w.poset) :
    ∃ a t T, E a w.O ∧ w.Tree a t T ∧ w.poset.below (code hz a t T) p.val ∧
      E i (w.Dom a) ∧ E j (w.Dom a) := by
  let B := binaryUnion hz (singleton hz i) (singleton hz j)
  have hs := WGroup.Small.union hz (single_small hz hi) (single_small hz hj)
  have hiB : E i B := (mem_binaryUnion hz _ _ _).mpr (.inl ((mem_singleton hz _ _).mpr rfl))
  have hjB : E j B := (mem_binaryUnion hz _ _ _).mpr (.inr ((mem_singleton hz _ _).mpr rfl))
  have hB := w.supported o hs ⟨i,hiB⟩
  rcases (w.mem_poset p.val).mp p.property with hp | ⟨b,s,S,hp,hb,hS⟩
  · obtain ⟨a,ha,he⟩ := hB.exists_order
    obtain ⟨t,T,hT⟩ := w.nonempty_tree ha
    exact ⟨a,t,T,ha,hT,Or.inl hp,he.symm ▸ hiB,he.symm ▸ hjB⟩
  · obtain ⟨a,ha,hab,hs⟩ := hB.enlarge b hb
    obtain ⟨t,T,hT,he⟩ := w.enlarge hb ha hab hS
    exact ⟨a,t,T,ha,hT,hp.symm ▸ ((w.below_code _ _ _ _ _ _).mpr he),hs i hiB,hs j hjB⟩

theorem covered_level {a t T n : M} (ha : E a w.O) (hT : w.Tree a t T) (hn : E n (omega hz)) :
    ∃ s S, w.Tree a s S ∧ w.Ext a s S a t T ∧ ∃ v, Rel E s n v := by
  obtain ⟨m,hm,ht⟩ := (finiteSequence_iff hz _ _).mp (seq_of_mem hz hT hT.stem)
  by_cases hn' : E n m
  · exact ⟨_,_,hT,w.ext_refl ha hT,ht.2 _ hn'⟩
  have hmn : Subset E m (succ hz n) := by
    intro k hk
    apply (mem_succ hz _ _).mpr
    rcases ordinal_trichotomy hz (natural_isOrdinal hz hm) (natural_isOrdinal hz hn) with h|rfl|h
    · exact .inl ((natural_isOrdinal hz hn).1 m h k hk)
    · exact .inl hk
    · exact (hn' h).elim
  obtain ⟨s,S,hS,he,hs⟩ := lengthen_tree hz (w.proper _ ha) hT
    (fun _ h => (mem_finiteSequences hz _ _).mp h) (function_domain hz ht) hm
    (succ_mem_omega hz hn) hmn
  exact ⟨_,_,hS,(w.ext_self ha hS hT).mpr he,(hs n).mp ((mem_succ hz _ _).mpr (.inr rfl))⟩

include o h in
theorem entry_total (i n : M) (hi : E i (product hz I (omega hz))) (hn : E n (omega hz))
    (p : Condition w.poset) : ∃ q : Condition w.poset, q ≤ p ∧ ∃ y, Entry E q.val i n y := by
  obtain ⟨a,t,T,ha,hT,hp,hi',_⟩ := two_coords o hi hi p
  obtain ⟨s,S,hS,he,v,hv⟩ := covered_level ha hT hn
  obtain ⟨_,_,hs⟩ := seq_of_mem hz hS hS.stem
  have hf := (h.vector a ha v).mp (rel_typed hz hs.1.1 hv).2
  obtain ⟨y,hy⟩ := hf.2 i hi'
  let r : Condition w.poset := ⟨_,(w.mem_code _ _ _).mpr ⟨ha,hT⟩⟩
  let q : Condition w.poset := ⟨_,(w.mem_code _ _ _).mpr ⟨ha,hS⟩⟩
  have hqr : q ≤ r := (w.below_code _ _ _ _ _ _).mpr he
  exact ⟨q,le_trans hqr hp,y,(entry_code hz _ _ _ _ _ _).mpr ⟨v,hv,hy⟩⟩

include o h in
theorem entry_separate (i j : M) (hi : E i (product hz I (omega hz)))
    (hj : E j (product hz I (omega hz))) (hne : i ≠ j) (p : Condition w.poset) :
    ∃ q : Condition w.poset, q ≤ p ∧ Diff E q.val i j := by
  obtain ⟨a,t,T,ha,hT,hp,hi',hj'⟩ := two_coords o hi hj p
  obtain ⟨X,hX,hX'⟩ := hT.splits t hT.stem (fun _ h => h)
  obtain ⟨v,hv,hd⟩ := h.distinct a ha i j hi' hj' hne X hX
  obtain ⟨hv',s,hs,ha'⟩ := (hX' v).mp hv
  have hf := (h.vector a ha v).mp hv'
  obtain ⟨y,hy⟩ := hf.2 i hi'
  obtain ⟨z,hz'⟩ := hf.2 j hj'
  have hts := append_subset ha'
  obtain ⟨S,hS,hS'⟩ := exists_cone hz hT hs hts (fun _ h => (mem_finiteSequences hz _ _).mp h)
  have he : w.Ext a s S a t T := (w.ext_self ha hS hT).mpr ⟨hts,fun x hx => ((hS' x).mp hx).1⟩
  let r : Condition w.poset := ⟨_,(w.mem_code _ _ _).mpr ⟨ha,hT⟩⟩
  let q : Condition w.poset := ⟨_,(w.mem_code _ _ _).mpr ⟨ha,hS⟩⟩
  have hqr : q ≤ r := (w.below_code _ _ _ _ _ _).mpr he
  obtain ⟨n,_,hn⟩ := ha'
  have hsv : Rel E s n v := ⟨orderedPair hz n v,(isOrderedPair_iff hz _ _ _).mpr rfl,
    (hn _).mpr (.inr ((isOrderedPair_iff hz _ _ _).mpr rfl))⟩
  exact ⟨q,le_trans hqr hp,n,y,z,(entry_code hz _ _ _ _ _ _).mpr ⟨v,hsv,hy⟩,
    (entry_code hz _ _ _ _ _ _).mpr ⟨v,hsv,hz'⟩,fun e => hd y hy (e.symm ▸ hz')⟩

include o h in
theorem rows : Rows w.poset hz I κ :=
  ⟨entry_typed h,entry_unique h,entry_mono h,entry_total o h,entry_separate o h⟩

end Berkeley.WNames
