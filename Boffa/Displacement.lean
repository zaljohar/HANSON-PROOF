import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Displacing small sets while fixing protected coordinates

This supplies the cardinal/permutation construction used on each coordinate
fiber in Lemma 2. It constructs an injection into the complement of the
forbidden coordinates, combines that injection with the identity on protected
coordinates, and proves that it extends to a permutation. No fresh set,
fresh equivalence, or displacing permutation is assumed as a hypothesis.

These are classical cardinal statements in Lean's metatheory. Their later
application inside an arbitrary ZFC ground model still requires the
first-order interpretation of this construction.
-/

namespace Boffa.Displacement

open Cardinal

universe u
variable {K : Type u}

/-- On a small domain, retain protected coordinates and send all remaining
coordinates along a fresh embedding. -/
noncomputable def protectedMap (S B U : Set K)
    (fresh : (S \ B : Set K) ↪ (Uᶜ : Set K)) : (S ∪ B : Set K) → K := by
  classical
  exact fun x => if hx : x.1 ∈ B then x.1
    else (fresh ⟨x.1, x.2.resolve_right hx, hx⟩).1

theorem protectedMap_injective (S B U : Set K) (hBU : B ⊆ U)
    (fresh : (S \ B : Set K) ↪ (Uᶜ : Set K)) :
    Function.Injective (protectedMap S B U fresh) := by
  classical
  intro x y hxy
  by_cases hx : x.1 ∈ B
  · by_cases hy : y.1 ∈ B
    · apply Subtype.ext
      simpa only [protectedMap, dif_pos hx, dif_pos hy] using hxy
    · have hyp : y.1 ∈ S \ B := ⟨y.2.resolve_right hy, hy⟩
      have heq : x.1 = (fresh ⟨y.1, hyp⟩).1 := by
        simpa only [protectedMap, dif_pos hx, dif_neg hy] using hxy
      exact ((fresh ⟨y.1, hyp⟩).2 (heq ▸ hBU hx)).elim
  · by_cases hy : y.1 ∈ B
    · have hxp : x.1 ∈ S \ B := ⟨x.2.resolve_right hx, hx⟩
      have heq : (fresh ⟨x.1, hxp⟩).1 = y.1 := by
        simpa only [protectedMap, dif_neg hx, dif_pos hy] using hxy
      exact ((fresh ⟨x.1, hxp⟩).2 (heq.symm ▸ hBU hy)).elim
    · have hxp : x.1 ∈ S \ B := ⟨x.2.resolve_right hx, hx⟩
      have hyp : y.1 ∈ S \ B := ⟨y.2.resolve_right hy, hy⟩
      have heq : (fresh ⟨x.1, hxp⟩).1 = (fresh ⟨y.1, hyp⟩).1 := by
        simpa only [protectedMap, dif_neg hx, dif_neg hy] using hxy
      have heq' : (⟨x.1, hxp⟩ : (S \ B : Set K)) = ⟨y.1, hyp⟩ :=
        fresh.injective (Subtype.ext heq)
      exact Subtype.ext (congrArg (fun z : (S \ B : Set K) => z.1) heq')

/-- If the union of the used, forbidden, and protected coordinates is smaller
than an infinite carrier, a permutation fixes the protected coordinates and
moves every unprotected used coordinate outside the forbidden set. -/
theorem exists_perm_of_union_small [Infinite K] (S T B : Set K)
    (hsmall : #(S ∪ T ∪ B : Set K) < #K) :
    ∃ σ : Equiv.Perm K,
      (∀ x ∈ B, σ x = x) ∧
      (∀ x ∈ S \ B, σ x ∉ T) := by
  classical
  let U : Set K := S ∪ T ∪ B
  have hcompl : #(Uᶜ : Set K) = #K :=
    Cardinal.mk_compl_of_infinite U hsmall
  have hle : #(S \ B : Set K) ≤ #(Uᶜ : Set K) := by
    rw [hcompl]
    exact Cardinal.mk_set_le _
  obtain ⟨fresh⟩ : Nonempty ((S \ B : Set K) ↪ (Uᶜ : Set K)) :=
    (Cardinal.le_def _ _).mp hle
  have hBU : B ⊆ U := fun _ hx => Or.inr hx
  let f : (S ∪ B : Set K) ↪ K :=
    ⟨protectedMap S B U fresh, protectedMap_injective S B U hBU fresh⟩
  have hdomain : #(S ∪ B : Set K) < #K := by
    apply lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) hsmall
    intro x hx
    exact hx.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr h)
  obtain ⟨σ, hσ⟩ :=
    Cardinal.extend_function_of_lt f hdomain ⟨Equiv.refl K⟩
  refine ⟨σ, ?_, ?_⟩
  · intro x hx
    have hσx := hσ ⟨x, Or.inr hx⟩
    change σ x = protectedMap S B U fresh ⟨x, Or.inr hx⟩ at hσx
    simpa only [protectedMap, dif_pos hx] using hσx
  · intro x hx hxT
    have heq : σ x = (fresh ⟨x, hx⟩).1 := by
      have hσx := hσ ⟨x, Or.inl hx.1⟩
      change σ x = protectedMap S B U fresh ⟨x, Or.inl hx.1⟩ at hσx
      simpa only [protectedMap, dif_neg hx.2] using hσx
    apply (fresh ⟨x, hx⟩).2
    exact Or.inl (Or.inr (heq ▸ hxT))

/-- The small-coordinate form needed for the forcing fibers. The infinite
cardinal bound `κ` need not be regular for this finite-union construction. -/
theorem exists_perm_of_small (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (hcarrier : κ ≤ #K) (S T B : Set K)
    (hS : #S < κ) (hT : #T < κ) (hB : #B < κ) :
    ∃ σ : Equiv.Perm K,
      (∀ x ∈ B, σ x = x) ∧
      (∀ x ∈ S \ B, σ x ∉ T) := by
  letI : Infinite K := Cardinal.aleph0_le_mk_iff.mp (hκ.trans hcarrier)
  have hST : #(S ∪ T : Set K) < κ :=
    (Cardinal.mk_union_le S T).trans_lt (Cardinal.add_lt_of_lt hκ hS hT)
  have hSTB : #(S ∪ T ∪ B : Set K) < κ :=
    (Cardinal.mk_union_le (S ∪ T) B).trans_lt
      (Cardinal.add_lt_of_lt hκ hST hB)
  exact exists_perm_of_union_small S T B (hSTB.trans_le hcarrier)

/-- Equivalent image-disjointness formulation. -/
theorem exists_perm_image_disjoint (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (hcarrier : κ ≤ #K) (S T B : Set K)
    (hS : #S < κ) (hT : #T < κ) (hB : #B < κ) :
    ∃ σ : Equiv.Perm K,
      (∀ x ∈ B, σ x = x) ∧ Disjoint (σ '' (S \ B)) T := by
  obtain ⟨σ, hfix, hmove⟩ := exists_perm_of_small κ hκ hcarrier S T B hS hT hB
  refine ⟨σ, hfix, Set.disjoint_left.mpr ?_⟩
  rintro y ⟨x, hx, rfl⟩ hy
  exact hmove x hx hy

end Boffa.Displacement
