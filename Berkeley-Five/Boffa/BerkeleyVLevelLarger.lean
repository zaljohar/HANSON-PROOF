import Boffa.BerkeleyVLevelFix
import Boffa.BerkeleyMeasure

/-! Lemma 3 using the elementary embedding of the full level Vη from §2. -/
namespace Berkeley
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalCardinals InternalInfiniteCardinals
  InternalCumulativeHierarchy InternalFormulaCodes InternalBoundedAbsoluteness
  InternalInduction
universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

/-- The critical embedding has the whole of Vκ pointwise fixed.
Neither a pinned parameter nor a fixed hierarchy graph is required. -/
theorem fixed_below_critical {η T e κ : M} (hT : IsLevel E η T)
    (hlim : ∀ i, E i η → E (succ hz i) η) (j : Emb E T e) (hκη : E κ η)
    (hfix : ∀ i, E i κ → Rel E e i i) {A : M} (hA : IsLevel E κ A) :
    ∀ x, E x A → Rel E e x x := by
  have hAt := isLevel_mono hz hA hT (hT.1.1 _ hκη)
  intro x hx
  obtain ⟨i,hi,B,hB,hxB⟩ := (isLevel_mem_iff hz hA _).mp hx
  have hκs := (mem_succ hz κ κ).mpr (Or.inr rfl)
  obtain ⟨g',hg',_⟩ := exists_unique_hierarchy hz (isOrdinal_succ hz hA.1)
  have hgt' := hierarchy_mem hz hT hlim (hlim _ hκη) hg'
  obtain ⟨hb,hp⟩ := fixed_cumulative hz j (isOrdinal_succ hz hA.1) hκs hfix hg' hgt' hi hB
  exact j.fixes_subset hz hb hp (hAt _ hx) hxB

/-- Apply the Berkeley property to Vη itself, with a limit strictly
between Δ and η. This gives η > Δ+ω and hence all the closure needed
for the seed computation. -/
theorem larger_embedding {Δ β : M} (hb : IsBerkeley E hz Δ) (hβ : E β Δ) :
    ∃ η T κ e K, IsLevel E η T ∧ E Δ η ∧ (∀ i, E i η → E (succ hz i) η) ∧
      (∃ γ, IsOrdinal E γ ∧ E Δ γ ∧ E γ η ∧ ∀ i, E i γ → E (succ hz i) γ) ∧
      Emb E T e ∧ E β κ ∧ E κ Δ ∧ E κ K ∧ Rel E e κ K ∧ ∀ x, E x κ → Rel E e x x := by
  obtain ⟨η,hη,hΔη,hlim,hγ⟩ := large_limit hz hb.1.1 hb.2.1
  have hT := isLevel_level hz η hη
  have ht := isLevel_transitive hz hT
  have hΔt := isLevel_contains_index hz hT _ hΔη
  obtain ⟨κ,e,hβκ,hκ,hf,hm,hfix,hel⟩ := hb.2.2 _ ht hΔt _ hβ
  have j : Emb E (level hz η hη) e := ⟨ht,hf,hel⟩
  obtain ⟨K,hK⟩ := hf.2 _ (ht _ hΔt _ hκ)
  have hκK := j.critical_lt hz (isOrdinal_of_mem hb.1.1 hκ) hK hm hfix
  exact ⟨η,_,κ,e,K,hT,hΔη,hlim,hγ,j,hβκ,hκ,hκK,hK,hfix⟩

/-- Lemma 3. For the application ξ = θ+ω. The extra lower bound θ+3
allows the same conclusion for arbitrary ξ below Δ. -/
theorem larger_level {Δ θ ξ D C : M} (hb : IsBerkeley E hz Δ)
    (hξ : E ξ Δ) (hθ : E θ Δ) (hw : E (omega hz) θ)
    (hD : IsLevel E θ D)
    (hC : ∀ f, E f C ↔ IsFunction E f D (numeral hz 3)) :
    ∃ κ U, E ξ κ ∧ E κ Δ ∧ Derived E hz κ C U := by
  have hΔ := hb.1.1
  have hs := infinite_cardinal_successor_closed hz hb.1 (hΔ.1 _ hb.2.1)
  let α := succ hz (succ hz (succ hz θ))
  have hα : E α Δ := hs _ (hs _ (hs _ hθ))
  have hbnd : ∃ β, E β Δ ∧ (ξ = β ∨ E ξ β) ∧ (α = β ∨ E α β) := by
    rcases hΔ.2.2 ξ hξ α hα with h|rfl|h
    · exact ⟨α,hα,.inr h,.inl rfl⟩
    · exact ⟨_,hα,.inl rfl,.inl rfl⟩
    · exact ⟨ξ,hξ,.inl rfl,.inr h⟩
  obtain ⟨β,hβ,hξβ,hαβ⟩ := hbnd
  obtain ⟨η,T,κ,e,K,hT,hΔη,hlim,_,j,hβκ,hκ,hκK,hK,hfix⟩ :=
    larger_embedding hz hb hβ
  have ho := isOrdinal_of_mem hΔ hκ
  have hξκ : E ξ κ := hξβ.elim (fun h => h.symm ▸ hβκ) (ho.1 _ hβκ _)
  have hακ : E α κ := hαβ.elim (fun h => h.symm ▸ hβκ) (ho.1 _ hβκ _)
  have hwκ : E (omega hz) κ := ho.1 _ hακ _
    ((mem_succ hz _ _).mpr (Or.inl ((mem_succ hz _ _).mpr (Or.inl
      ((mem_succ hz _ _).mpr (Or.inl hw))))))
  have hκη := hT.1.1 _ hΔη _ hκ
  have hκT := isLevel_contains_index hz hT _ hκη
  have hωT := j.tr _ hκT _ hwκ
  have hpow := isLevel_power_mem hz hT hlim hκT
  have hA := isLevel_level hz κ ho
  have hfixed := fixed_below_critical hz hT hlim j hκη hfix hA
  have h3 : Subset E (numeral hz 3) D := fun y hy =>
    isLevel_contains_index hz hD y (hD.1.1 _ hw _
      (omega_transitive hz _ (numeral_mem_omega hz 3) y hy))
  have hCA : E C (level hz κ ho) := by
    refine (isLevel_mem_iff hz hA C).mpr ⟨α,hακ,_,
      isLevel_successor hz (isLevel_successor hz (isLevel_successor hz hD)),?_⟩
    intro f hf
    apply (mem_power hz _ _).mpr
    intro p hp
    obtain ⟨x,hx,y,hy,hxy⟩ := ((hC f).mp hf).1.1 p hp
    rw [(isOrderedPair_iff hz _ _ _).mp hxy]
    exact orderedPair_mem_doublePower hz hx (h3 _ hy)
  have hCC := hfixed _ hCA
  have hCT := (rel_typed hz j.fn.1.1 hCC).1
  have hCf := fun f hf => hfixed f (isLevel_transitive hz hA C hCA f hf)
  obtain ⟨U,hU⟩ := derive hz j hK hκK (hfix _ hwκ) hwκ ho hfix hpow
    (fun _ hf => level_graph_mem hz hT hlim hωT hpow hf.1.1)
    hCC hCf (fun _ hf => level_graph_mem hz hT hlim hκT hCT hf.1.1)
  exact ⟨κ,U,hξκ,hκ,hU⟩

end Berkeley
