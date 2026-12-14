import Boffa.InternalNameActionStep

/-!
# Inverting a concrete ground-coded name action step

For an actual relation name τ and ground-coded graphs H,F of bijections on
child names and conditions, the name action is the Separation object from
`InternalNameActionStep`.  Under exact graph specifications, applying the
inverse graphs to that *actual* object returns τ.

This works for arbitrary ground relation objects and does not assume external
finiteness. It is local: constructing the global recursively defined H on all
hereditary names is still an outstanding obligation.
-/

namespace Boffa.InternalNameActionInverse

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalNameActionStep

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Exactness of a ground graph for a function, restricted to its typed domain.
The existence of this graph is a separate internal construction. -/
def Represents (E : M → M → Prop)
    (F D C : M) (f : M → M) : Prop :=
  (∀ x : M, E x D → E (f x) C) ∧
  (∀ x y : M, E x D → E y C → (Rel E F x y ↔ y = f x))

/-- The local name-renaming construction is reversible using the *actual*
forward and backward graph objects; no external set image is substituted. -/
theorem actionStep_inverse (hZF : ZFModel E)
    (τ H F Hinv Finv D P D' P' : M)
    (name condition : M ≃ M)
    (hτ : IsRelation E τ D P)
    (hH : Represents E H D D' name)
    (hF : Represents E F P P' condition)
    (hHi : Represents E Hinv D' D name.symm)
    (hFi : Represents E Finv P' P condition.symm) :
    actionStep hZF (actionStep hZF τ H F D' P') Hinv Finv D P = τ := by
  apply graph_ext hZF
    (actionStep_typed hZF (actionStep hZF τ H F D' P') Hinv Finv D P)
    hτ
  intro x q
  constructor
  · intro hxq
    obtain ⟨hxD, hqP, a, p, hap, hax, hpq⟩ :=
      (actionStep_spec hZF (actionStep hZF τ H F D' P') Hinv Finv D P x q).mp hxq
    obtain ⟨haD, hpP, x', q', hx'q', hx'a, hq'p⟩ :=
      (actionStep_spec hZF τ H F D' P' a p).mp hap
    obtain ⟨hx'D, hq'P⟩ := rel_typed hZF hτ hx'q'
    have ha : a = name x' := (hH.2 x' a hx'D haD).mp hx'a
    have hp : p = condition q' := (hF.2 q' p hq'P hpP).mp hq'p
    have hx : x = name.symm a := (hHi.2 a x haD hxD).mp hax
    have hq : q = condition.symm p := (hFi.2 p q hpP hqP).mp hpq
    have hxx : x = x' := by
      calc
        x = name.symm a := hx
        _ = name.symm (name x') := congrArg name.symm ha
        _ = x' := name.symm_apply_apply x'
    have hqq : q = q' := by
      calc
        q = condition.symm p := hq
        _ = condition.symm (condition q') := congrArg condition.symm hp
        _ = q' := condition.symm_apply_apply q'
    rw [hxx, hqq]
    exact hx'q'
  · intro hxq
    obtain ⟨hxD, hqP⟩ := rel_typed hZF hτ hxq
    have haD := hH.1 x hxD
    have hpP := hF.1 q hqP
    have hfwd : Rel E (actionStep hZF τ H F D' P')
        (name x) (condition q) := by
      apply (actionStep_spec hZF τ H F D' P' (name x) (condition q)).mpr
      exact ⟨haD, hpP, x, q, hxq,
        (hH.2 x (name x) hxD haD).mpr rfl,
        (hF.2 q (condition q) hqP hpP).mpr rfl⟩
    apply (actionStep_spec hZF (actionStep hZF τ H F D' P')
      Hinv Finv D P x q).mpr
    refine ⟨hxD, hqP, name x, condition q, hfwd, ?_, ?_⟩
    · exact (hHi.2 (name x) x haD hxD).mpr (name.symm_apply_apply x).symm
    · exact (hFi.2 (condition q) q hpP hqP).mpr
        (condition.symm_apply_apply q).symm

end Boffa.InternalNameActionInverse
