import Boffa.BerkeleyMeasure

/-! The larger Berkeley cardinal, Section 2, Lemma 3. -/
namespace Berkeley
open Boffa Boffa.MembershipLanguage Boffa.InternalFunctionFormulas
  Boffa.InternalSets Boffa.InternalFunctions Boffa.InternalOmega Boffa.InternalOrdinals
  Boffa.InternalFormulaCodes Boffa.InternalInfiniteCardinals
  Boffa.InternalCumulativeHierarchy

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

private theorem graph_bound {f A B D : M} (hf : IsFunction E f A B)
    (ha : Subset E A D) (hb : Subset E B D) :
    E f (power hz (power hz (power hz D))) := by
  apply (mem_power hz _ _).mpr
  intro p hp
  obtain ⟨x,hx,y,hy,hxy⟩ := hf.1.1 p hp
  rw [(isOrderedPair_iff hz _ _ _).mp hxy]
  exact orderedPair_mem_doublePower hz (ha _ hx) (hb _ hy)

private theorem powers_subset {a b : M} (hab : Subset E a b) :
    Subset E (power hz a) (power hz b) :=
  fun x hx => (mem_power hz _ _).mpr
    (fun y hy => hab y ((mem_power hz x _).mp hx y hy))

/-- The color set is a ground object built by Separation. -/
theorem colors_exist (D : M) :
    ∃ C, ∀ f, E f C ↔ IsFunction E f D (numeral hz 3) := by
  obtain ⟨C,hC⟩ := hz.separation 2 functionFormula (params2 D (numeral hz 3))
    (power hz (product hz D (numeral hz 3)))
  refine ⟨C,fun f => ?_⟩
  rw [hC f,realize_functionFormula,mem_power hz,← relation_iff_subset_product hz]
  exact ⟨fun h => h.2,fun h => ⟨h.1.1,h⟩⟩

/-- Work above an arbitrary prescribed bound ξ below Δ, and also above
θ+3, enough to capture the functions D → 3. In the paper ξ is θ+ω.
The parameter trick from Lemma 2 lets us use a transitive hull containing
all the necessary sets and fix the actual hierarchy graph. -/
theorem larger {Δ θ ξ D C : M} (hb : IsBerkeley E hz Δ)
    (hξ : E ξ Δ) (hθ : E θ Δ) (hw : E (omega hz) θ)
    (hD : IsLevel E θ D)
    (hC : ∀ f, E f C ↔ IsFunction E f D (numeral hz 3)) :
    ∃ κ U, E ξ κ ∧ E κ Δ ∧ Derived E hz κ C U := by
  have hΔ := hb.1.1
  have hs := infinite_cardinal_successor_closed hz hb.1 (hΔ.1 _ hb.2.1)
  let α := succ hz (succ hz (succ hz θ))
  have hα : E α Δ := hs _ (hs _ (hs _ hθ))
  have hbnd : ∃ β, E β Δ ∧ (ξ = β ∨ E ξ β) ∧
      (α = β ∨ E α β) := by
    rcases hΔ.2.2 ξ hξ α hα with h | rfl | h
    · exact ⟨α,hα,Or.inr h,Or.inl rfl⟩
    · exact ⟨_,hα,Or.inl rfl,Or.inl rfl⟩
    · exact ⟨ξ,hξ,Or.inl rfl,Or.inr h⟩
  obtain ⟨β,hβ,hξβ,hαβ⟩ := hbnd
  obtain ⟨g,hg,_⟩ := exists_unique_hierarchy hz hΔ
  let A := binaryUnion hz Δ (binaryUnion hz C (power hz Δ))
  let B := power hz (power hz (power hz A))
  obtain ⟨T,κ,e,K,j,hβκ,hκ,hκK,hK,hfix,_,hp⟩ :=
    critical hz hb hβ (orderedPair hz g (orderedPair hz C B))
  obtain ⟨hg',hp'⟩ := j.unpin hz hp
  obtain ⟨hC',hB⟩ := j.unpin hz hp'
  have ho := isOrdinal_of_mem hΔ hκ
  have hξκ : E ξ κ := hξβ.elim (fun h => h.symm ▸ hβκ) (ho.1 _ hβκ _)
  have hακ : E α κ := hαβ.elim (fun h => h.symm ▸ hβκ) (ho.1 _ hβκ _)
  have hwκ : E (omega hz) κ := ho.1 _ hακ _
    ((mem_succ hz _ _).mpr (Or.inl ((mem_succ hz _ _).mpr (Or.inl
      ((mem_succ hz _ _).mpr (Or.inl hw))))))
  have hAΔ : Subset E Δ A := fun y hy => (mem_binaryUnion hz _ _ _).mpr (Or.inl hy)
  have hAC : Subset E C A := fun y hy => (mem_binaryUnion hz _ _ _).mpr
    (Or.inr ((mem_binaryUnion hz _ _ _).mpr (Or.inl hy)))
  have hAP : Subset E (power hz κ) A := fun y hy => (mem_binaryUnion hz _ _ _).mpr
    (Or.inr ((mem_binaryUnion hz _ _ _).mpr
      (Or.inr (powers_subset hz (hΔ.1 _ hκ) y hy))))
  have hBT := (rel_typed hz j.fn.1.1 hB).1
  have lower (x : M) (hx : E (power hz x) T) : E x T :=
    j.tr _ hx _ ((mem_power hz x x).mpr (fun _ h => h))
  have hPT : E (power hz κ) T := j.tr _ (lower _ (lower _ hBT)) _
    ((mem_power hz _ _).mpr hAP)
  have hseq : ∀ f, IsFunction E f (omega hz) (power hz κ) → E f T :=
    fun _ hf => j.tr _ hBT _ (graph_bound hz hf
      (fun y hy => hAΔ _ (hΔ.1 _ hb.2.1 y hy)) hAP)
  have hfun : ∀ f, IsFunction E f κ C → E f T :=
    fun _ hf => j.tr _ hBT _ (graph_bound hz hf
      (fun y hy => hAΔ _ (hΔ.1 _ hκ y hy)) hAC)
  have hCfix : ∀ f, E f C → Rel E e f f := by
    intro f hf
    have h3 : Subset E (numeral hz 3) D := fun y hy =>
      isLevel_contains_index hz hD y (hD.1.1 _ hw _
        (omega_transitive hz _ (numeral_mem_omega hz 3) y hy))
    exact fixed_levels hz j hΔ hκ hfix hg hg' hακ
      (isLevel_successor hz (isLevel_successor hz (isLevel_successor hz hD))) f
      (graph_bound hz ((hC f).mp hf) (fun _ h => h) h3)
  obtain ⟨U,hU⟩ := derive hz j hK hκK (hfix _ hwκ) hwκ ho hfix hPT hseq hC' hCfix hfun
  exact ⟨κ,U,hξκ,hκ,hU⟩

end Berkeley
