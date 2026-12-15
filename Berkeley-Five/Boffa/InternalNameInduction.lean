import Boffa.InternalTransitiveClosure
import Boffa.InternalSetNames
import Boffa.InternalInduction

namespace Boffa.InternalNameInduction
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalInduction InternalTransitiveClosure

universe u
variable {M : Type u} {E : M → M → Prop}

def members {n : ℕ} (φ : Formula (n+1)) : Formula (n+1) :=
  .all ((Formula.member 0 1).implies
    (φ.rename (Fin.cases 0 (fun i => i.succ.succ))))

theorem realize_members {n : ℕ} (φ : Formula (n+1)) (x : M) (v : Fin n → M) :
    Realize E (members φ) (extend x v) ↔
    ∀ y, E y x → Realize E φ (extend y v) := by
  change (∀ y, E y x → Realize E (φ.rename _) (extend y (extend x v))) ↔ _
  apply forall_congr'
  intro y
  rw [realize_rename]
  have he : (fun i : Fin (n+1) => extend y (extend x v)
      (Fin.cases 0 (fun j => j.succ.succ) i)) = extend y v := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  rw [he]

/-- The first component of a member pair lies three membership steps down.
Strengthening the induction predicate by two levels lets ordinary internal
Foundation handle this dependency, even for externally ill-founded models. -/
theorem child_induction (hZF : ZFModel E) {n : ℕ} (φ : Formula (n+1))
    (v : Fin n → M) (Q : M → Prop)
    (spec : ∀ x, Realize E φ (extend x v) ↔ Q x)
    (step : ∀ x, (∀ y p, Rel E x y p → Q y) → Q x) (a : M) : Q a := by
  let T := transitiveClosure hZF (singleton hZF a)
  let ψ := φ.and ((members φ).and (members (members φ)))
  have hs : ∀ x, Realize E ψ (extend x v) ↔
      Q x ∧ (∀ y, E y x → Q y) ∧ (∀ y, E y x → ∀ z, E z y → Q z) := by
    intro x
    simp only [ψ, realize_and, realize_members, spec]
  suffices h : ∀ x, E x T → Realize E ψ (extend x v) from
    ((hs a).mp (h a (mem_transitiveClosure_singleton hZF a))).1
  apply transitive_bound_induction hZF T
    (fun x y hx hy => transitiveClosure_transitive hZF _ x hx y hy)
  intro x _ ih
  apply (hs x).mpr
  refine ⟨step x ?_, fun y hy => ((hs y).mp (ih y hy)).1,
    fun y hy => ((hs y).mp (ih y hy)).2.1⟩
  intro y p h
  have hp := (rel_iff_mem_orderedPair hZF x y p).mp h
  exact ((hs _).mp (ih _ hp)).2.2 (singleton hZF y)
    ((mem_orderedPair hZF _ y p).mpr (Or.inl rfl)) y
    ((mem_singleton hZF y y).mpr rfl)

end Boffa.InternalNameInduction
