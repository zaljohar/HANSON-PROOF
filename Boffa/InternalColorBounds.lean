import Boffa.InternalRankReservoir
import Boffa.InternalSetRanks
import Boffa.InternalDefinabilityHierarchy

namespace Boffa.InternalColorBounds

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOmega InternalOmegaSquared InternalOrdinals InternalOrderTypes
  InternalRankReservoir InternalCumulativeHierarchy

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)
local notation "w" => omega hz
local notation "ω²" => omegaSquared hz

/-- Use the actual lexicographic collapse of omega by omega. The value at
`(n+2,0)` is the manuscript's ordinal `ω · (n+2)`. -/
def BlockCut (E : M → M → Prop) (hz : ZFModel E) (f n α : M) : Prop :=
  Rel E f (orderedPair hz (succ hz (succ hz n)) (empty hz)) α

theorem block_mem {f n α : M} (hf : IsOrderIso E f (lexOrder hz w) (product hz w w) ω²)
    (ha : BlockCut E hz f n α) : E α ω² :=
  (rel_typed hz hf.1.1.1.1 ha).2

theorem exists_unique_cut {f n : M} (hf : IsOrderIso E f (lexOrder hz w) (product hz w w) ω²)
    (hn : E n w) : ∃! α, BlockCut E hz f n α := by
  obtain ⟨α,hα⟩ := hf.1.1.2 _ (pair_mem_product hz (succ_mem_omega hz (succ_mem_omega hz hn))
    (empty_mem_omega hz))
  exact ⟨α,hα,fun β hβ => hf.1.1.1.2 _ _ _ hβ hα⟩

theorem cut_mono {f n m α β : M} (hf : IsOrderIso E f (lexOrder hz w) (product hz w w) ω²)
    (hn : E n w) (hm : E m w) (hnm : E n m)
    (hα : BlockCut E hz f n α) (hβ : BlockCut E hz f m β) : E α β := by
  have hs {i j} (hj : E j w) (hij : E i j) : E (succ hz i) (succ hz j) := by
    have ho := natural_isOrdinal hz hj
    have hsub : Subset E (succ hz i) j := by
      intro x hx
      rcases (mem_succ hz _ _).mp hx with hx|hx
      · exact ho.1 _ hij _ hx
      · exact hx.symm ▸ hij
    exact (mem_succ hz _ _).mpr ((ordinal_subset_initial hz (isOrdinal_succ hz
      (isOrdinal_of_mem ho hij)) ho hsub).symm)
  apply (hf.2.2 _ _ _ _ hα hβ).mp
  exact (rel_lexOrder_pair hz (succ_mem_omega hz (succ_mem_omega hz hn))
    (empty_mem_omega hz) (succ_mem_omega hz (succ_mem_omega hz hm)) (empty_mem_omega hz)).mpr
      (Or.inl (hs (succ_mem_omega hz hm) (hs hm hnm)))

theorem cut_limit {f n α : M} (hf : IsOrderIso E f (lexOrder hz w) (product hz w w) ω²)
    (hn : E n w) (hα : BlockCut E hz f n α) : InternalDefinabilityHierarchy.IsLimit E α := by
  let a := succ hz (succ hz n)
  have ha : E a w := succ_mem_omega hz (succ_mem_omega hz hn)
  have hαord := isOrdinal_of_mem (omegaSquared_isOrdinal hz) (block_mem hz hf hα)
  have he : E (empty hz) w := empty_mem_omega hz
  have hnon : ¬ InternalOmega.IsEmpty E α := by
    intro h
    obtain ⟨x,hx⟩ := hf.1.1.2 _ (pair_mem_product hz (succ_mem_omega hz hn) he)
    have lt := (rel_lexOrder_pair hz (succ_mem_omega hz hn) he ha he).mpr
      (Or.inl ((mem_succ hz _ _).mpr (Or.inr rfl)))
    exact h x ((hf.2.2 _ _ _ _ hx hα).mp lt)
  refine ⟨hαord,hnon,?_⟩
  rintro ⟨b,hb⟩
  have hbα := (hb b).mpr (Or.inr rfl)
  obtain ⟨z,hz'⟩ := hf.2.1 b ((omegaSquared_isOrdinal hz).1 _ (block_mem hz hf hα) _ hbα)
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_product hz _ _ _).mp (rel_typed hz hf.1.1.1.1 hz').1
  have hia : E i a :=
    ((rel_lexOrder_pair hz hi hj ha he).mp ((hf.2.2 _ _ _ _ hz' hα).mpr hbα)).elim id
      (fun h => (mem_empty hz _ h.2).elim)
  have hj' := succ_mem_omega hz hj
  obtain ⟨c,hc⟩ := hf.1.1.2 _ (pair_mem_product hz hi hj')
  have hbc := (hf.2.2 _ _ _ _ hz' hc).mp ((rel_lexOrder_pair hz hi hj hi hj').mpr
    (Or.inr ⟨rfl,(mem_succ hz _ _).mpr (Or.inr rfl)⟩))
  have hcα := (hf.2.2 _ _ _ _ hc hα).mp ((rel_lexOrder_pair hz hi hj' ha he).mpr (Or.inl hia))
  rcases (hb c).mp hcα with hcb|heq
  · exact not_mem_self hz _ ((isOrdinal_of_mem hαord hbα).1 c hcb b hbc)
  · exact not_mem_self hz _ (heq ▸ hbc)

theorem product_subset_power (A B : M) :
    Subset E (product hz A B) (power hz (power hz (binaryUnion hz A B))) := by
  intro z hz'
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_product hz _ _ _).mp hz'
  apply (mem_power hz _ _).mpr
  intro x hx
  apply (mem_power hz _ _).mpr
  intro y hy
  have key : E x (pair hz (singleton hz a) (pair hz a b)) := hx
  rcases (mem_pair hz _ _ _).mp key with h|h
  · rw [h,mem_singleton hz] at hy
    exact (mem_binaryUnion hz _ _ _).mpr (Or.inl (hy.symm ▸ ha))
  · rw [h,mem_pair hz] at hy
    exact (mem_binaryUnion hz _ _ _).mpr (hy.elim
      (fun h => Or.inl (h.symm ▸ ha)) (fun h => Or.inr (h.symm ▸ hb)))

theorem product_mem_reservoir {A B : M} (hA : E A (reservoir hz)) (hB : E B (reservoir hz)) :
    E (product hz A B) (reservoir hz) :=
  reservoir_downward hz (reservoir_power_mem hz (reservoir_power_mem hz
    (reservoir_binaryUnion_mem hz hA hB))) (product_subset_power hz A B)

theorem sequence_mem_reservoir {s : M} (hs : IsFunction E s w w) : E s (reservoir hz) := by
  apply reservoir_downward hz (product_mem_reservoir hz (omega_mem_reservoir hz) (omega_mem_reservoir hz))
  intro z hz'
  obtain ⟨x,hx,y,hy,hp⟩ := hs.1.1 z hz'
  exact (mem_product hz _ _ _).mpr ⟨x,hx,y,hy,(isOrderedPair_iff hz z x y).mp hp⟩

theorem color_mem_reservoir {f s n α V d : M}
    (hf : IsOrderIso E f (lexOrder hz w) (product hz w w) ω²)
    (hs : IsFunction E s w w) (hα : BlockCut E hz f n α) (hV : IsLevel E α V)
    (hd : E d V) : E (orderedPair hz s d) (reservoir hz) := by
  have sub := isLevel_mono hz hV (reservoir_isLevel hz)
    ((omegaSquared_isOrdinal hz).1 _ (block_mem hz hf hα))
  obtain ⟨p,hp,hpd⟩ := (reservoir_pairClosed hz) s d (sequence_mem_reservoir hz hs) (sub _ hd)
  exact (isOrderedPair_iff hz p s d).mp hp ▸ hpd

end Boffa.InternalColorBounds
