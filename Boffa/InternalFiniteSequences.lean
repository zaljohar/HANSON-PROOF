import Boffa.InternalFunctionRestrictions
import Boffa.InternalPairClosedHull

/-!
# Actual internally finite sequence sets

Sequences are ground function graphs whose domains are members of the
model's own omega. One standard induction formula proves their membership
in a ground container closed under the indicated finite set operations.
The complete sequence set is constructed by Separation in an actual power
set. External finite tuples are not substituted for internal finite graphs.
-/

namespace Boffa.InternalFiniteSequences

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalOrdinals
  InternalOmega InternalPairClosedHull

universe u
variable {M : Type u} {E : M → M → Prop}

theorem function_eq_update_restrict (hZF : ZFModel E) {f n A y : M}
    (hf : IsFunction E f (succ hZF n) A) (hny : Rel E f n y) :
    f = update hZF (restrict hZF f n) n y := by
  apply hZF.extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, v, _, hp⟩ := hf.1.1 z hz
    apply (mem_update hZF z (restrict hZF f n) n y).mpr
    rcases (mem_succ hZF x n).mp hx with hxn | hxn
    · exact Or.inl ((mem_restrict hZF z f n).mpr ⟨hz, x, hxn, v, hp⟩)
    · subst x
      have hvy := hf.1.2 n v y ⟨z, hp, hz⟩ hny
      subst v
      exact Or.inr ((isOrderedPair_iff hZF z n y).mp hp)
  · intro hz
    rcases (mem_update hZF z (restrict hZF f n) n y).mp hz with hold | hnew
    · exact restrict_subset hZF f n z hold
    · exact hnew.symm ▸ (rel_iff_mem_orderedPair hZF f n y).mp hny

/-- Slots `[n,D]`: every actual function with domain n and values in D is in D. -/
def finiteGraphClosedFormula : Formula 2 :=
  .all ((functionFormula.rename (ternaryVars 0 1 2)).implies (Formula.member 0 2))

@[simp] theorem realize_finiteGraphClosedFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E finiteGraphClosedFormula env ↔
      ∀ f : M, IsFunction E f (env 0) (env 1) → E f (env 1) := by
  simp only [finiteGraphClosedFormula, Realize, realize_rename, realize_functionFormula]
  rfl

/-- Internal formula induction includes every nonstandard finite domain. -/
theorem finiteFunction_mem_of_closed (hZF : ZFModel E) {D : M}
    (hω : Subset E (omega hZF) D) (he : E (empty hZF) D)
    (hsingle : ∀ x : M, E x D → E (singleton hZF x) D)
    (hpair : PairClosed E D)
    (hunion : ∀ x y : M, E x D → E y D → E (binaryUnion hZF x y) D)
    {n f : M} (hn : E n (omega hZF)) (hf : IsFunction E f n D) : E f D := by
  have hind := omega_induction hZF finiteGraphClosedFormula (fun _ : Fin 1 => D) ?_ ?_
  · exact (realize_finiteGraphClosedFormula E _).mp (hind n hn) f hf
  · apply (realize_finiteGraphClosedFormula E _).mpr
    intro g hg
    have hge : g = empty hZF := by
      apply empty_unique hZF
      intro z hz
      obtain ⟨x, hx, _⟩ := hg.1.1 z hz
      exact mem_empty hZF x hx
    exact hge.symm ▸ he
  · intro k hk ih
    apply (realize_finiteGraphClosedFormula E _).mpr
    intro g hg
    have hrest := restrict_function hZF hg
      (show Subset E k (succ hZF k) from fun x hx => (mem_succ hZF x k).mpr (Or.inl hx))
    have hrD := (realize_finiteGraphClosedFormula E _).mp ih (restrict hZF g k) hrest
    obtain ⟨y, hky⟩ := hg.2 k ((mem_succ hZF k k).mpr (Or.inr rfl))
    have hyD := (rel_typed hZF hg.1.1 hky).2
    have hpD := (pairClosed_iff hZF D).mp hpair k y (hω k hk) hyD
    have hup : E (update hZF (restrict hZF g k) k y) D :=
      hunion _ _ hrD (hsingle _ hpD)
    exact (function_eq_update_restrict hZF hg hky).symm ▸ hup

def IsFiniteSequence (E : M → M → Prop) (f A : M) : Prop :=
  ∃ n : M, IsNatural E n ∧ IsFunction E f n A

def finiteSequenceFormula : Formula 2 :=
  ((naturalFormula.rename (unaryVars 0)).and
    (functionFormula.rename (ternaryVars 1 0 2))).exists_

@[simp] theorem realize_finiteSequenceFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E finiteSequenceFormula env ↔ IsFiniteSequence E (env 0) (env 1) := by
  simp only [finiteSequenceFormula, realize_exists, realize_and, realize_rename,
    realize_naturalFormula, realize_functionFormula, IsFiniteSequence]
  rfl

theorem finiteSequence_iff (hZF : ZFModel E) (f A : M) :
    IsFiniteSequence E f A ↔ ∃ n : M, E n (omega hZF) ∧ IsFunction E f n A := by
  simp only [IsFiniteSequence, mem_omega]

/-- The full internally finite sequence set exists as an actual set. -/
theorem exists_finiteSequences (hZF : ZFModel E) (A : M) :
    ∃ S : M, ∀ f : M, E f S ↔ IsFiniteSequence E f A := by
  obtain ⟨S, hS⟩ := hZF.separation 1 finiteSequenceFormula (fun _ : Fin 1 => A)
    (power hZF (product hZF (omega hZF) A))
  refine ⟨S, ?_⟩
  intro f
  rw [hS f, realize_finiteSequenceFormula]
  change (E f (power hZF (product hZF (omega hZF) A)) ∧ IsFiniteSequence E f A) ↔ _
  constructor
  · exact fun h => h.2
  · intro hf
    refine ⟨?_, hf⟩
    obtain ⟨n, hn, hfn⟩ := (finiteSequence_iff hZF f A).mp hf
    apply (mem_power hZF f _).mpr
    apply (relation_iff_subset_product hZF f (omega hZF) A).mp
    exact relation_mono hfn.1.1 (omega_transitive hZF n hn) (fun _ h => h)

noncomputable def finiteSequences (hZF : ZFModel E) (A : M) : M :=
  Classical.choose (exists_finiteSequences hZF A)

theorem mem_finiteSequences (hZF : ZFModel E) (A f : M) :
    E f (finiteSequences hZF A) ↔ IsFiniteSequence E f A :=
  Classical.choose_spec (exists_finiteSequences hZF A) f

theorem finiteSequences_subset_of_closed (hZF : ZFModel E) {A D : M}
    (hA : Subset E A D) (hω : Subset E (omega hZF) D) (he : E (empty hZF) D)
    (hsingle : ∀ x : M, E x D → E (singleton hZF x) D)
    (hpair : PairClosed E D)
    (hunion : ∀ x y : M, E x D → E y D → E (binaryUnion hZF x y) D) :
    Subset E (finiteSequences hZF A) D := by
  intro f hf
  obtain ⟨n, hn, hfn⟩ := (finiteSequence_iff hZF f A).mp
    ((mem_finiteSequences hZF A f).mp hf)
  have hfD : IsFunction E f n D :=
    ⟨⟨relation_mono hfn.1.1 (fun _ h => h) hA, hfn.1.2⟩, hfn.2⟩
  exact finiteFunction_mem_of_closed hZF hω he hsingle hpair hunion hn hfD

end Boffa.InternalFiniteSequences
