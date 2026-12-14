import Boffa.FiniteNameGenericTransport

/-!
# Equivariance of concrete finite-rank name interpretation

Unlike `ActiveChild`, which only tests a labelled child, `interpret` recursively
computes the sets represented by the children of each finite-rank name. The
main theorem proves **semantic** invariance: simultaneously renaming the name
and transporting the generic predicate produces the identical interpreted set.

This deliberately concerns the external finite-rank, finitely branching datatype
`RankBoundedNameAction.Name`. It does not prove the internal recursion on all
set-coded hereditary names in an arbitrary (possibly ill-founded) ZFC model.
-/

namespace Boffa.FiniteNameInterpretation

open Boffa.RankBoundedNameAction Boffa.FiniteNameGenericTransport

universe u
variable {P : Type u}

/-- Values at a depth are genuine nested sets, not merely active-child tests. -/
def Value : Nat → Type
  | 0 => PUnit
  | n + 1 => Set (Value n)

local instance nameMembership {n : Nat} : Membership (Name P n × P) (Name P (n+1)) :=
  inferInstanceAs (Membership (Name P n × P) (List (Name P n × P)))

local instance valueMembership {n : Nat} : Membership (Value n) (Value (n+1)) :=
  inferInstanceAs (Membership (Value n) (Set (Value n)))

/-- Recursive interpretation of a finite-rank name by a generic predicate.
A successor name contains exactly the interpreted values of its active
condition-labelled children. -/
def interpret : (n : Nat) → (P → Prop) → Name P n → Value n
  | 0, _, _ => PUnit.unit
  | n + 1, G, children =>
      {v | ∃ a : Name P n, ∃ p : P,
        (a, p) ∈ children ∧ G p ∧ v = interpret n G a}

@[simp] theorem mem_interpret_succ (n : Nat) (G : P → Prop)
    (children : Name P (n + 1)) (v : Value n) :
    v ∈ interpret (n + 1) G children ↔
      ∃ a : Name P n, ∃ p : P,
        (a, p) ∈ children ∧ G p ∧ v = interpret n G a := by
  rfl

/-- The semantic content is unchanged by simultaneous transport of the
forcing conditions, generic predicate, and hereditary name. -/
theorem interpret_transport (σ : P ≃ P) (G : P → Prop) :
    ∀ (n : Nat) (t : Name P n),
      interpret n (transported σ G) (act σ n t) = interpret n G t := by
  intro n
  induction n with
  | zero =>
      intro t
      cases t
      rfl
  | succ n ih =>
      intro t
      apply Set.ext
      intro v
      constructor
      · intro hv
        change (∃ a : Name P n, ∃ p : P,
          (a, p) ∈ act σ (n + 1) t ∧ transported σ G p ∧
            v = interpret n (transported σ G) a) at hv
        obtain ⟨a, p, hmem, hgen, heval⟩ := hv
        change (a, p) ∈ t.map (fun entry => (act σ n entry.1, σ entry.2)) at hmem
        obtain ⟨⟨b, q⟩, hbq, heq⟩ := List.mem_map.mp hmem
        have ha : act σ n b = a := congrArg Prod.fst heq
        have hp : σ q = p := congrArg Prod.snd heq
        subst a
        subst p
        refine ⟨b, q, hbq, ?_, ?_⟩
        · simpa [transported] using hgen
        · simpa only [ih b] using heval
      · intro hv
        change (∃ a : Name P n, ∃ p : P,
          (a, p) ∈ t ∧ G p ∧ v = interpret n G a) at hv
        obtain ⟨a, p, hmem, hgen, heval⟩ := hv
        change (∃ a : Name P n, ∃ p : P,
          (a, p) ∈ act σ (n + 1) t ∧ transported σ G p ∧
            v = interpret n (transported σ G) a)
        refine ⟨act σ n a, σ p, ?_, ?_, ?_⟩
        · change (act σ n a, σ p) ∈
            t.map (fun entry => (act σ n entry.1, σ entry.2))
          exact List.mem_map.mpr ⟨(a, p), hmem, rfl⟩
        · simpa [transported] using hgen
        · simpa only [ih a] using heval

/-- Every active labelled child contributes its interpreted value. The
converse is intentionally not claimed: distinct names may have equal values. -/
theorem activeChild_sound (G : P → Prop) (n : Nat)
    (a : Name P n) (b : Name P (n + 1))
    (h : ActiveChild G a b) :
    interpret n G a ∈ interpret (n + 1) G b := by
  obtain ⟨p, hp, hchild⟩ := h
  exact ⟨a, p, hchild, hp, rfl⟩

/-- Finite-rank atomic equality of interpreted objects is invariant under
transport. This is value equality, not forcing equality of hereditary names. -/
theorem equality_transport (σ : P ≃ P) (G : P → Prop)
    (n : Nat) (a b : Name P n) :
    (interpret n (transported σ G) (act σ n a) =
      interpret n (transported σ G) (act σ n b)) ↔
    (interpret n G a = interpret n G b) := by
  rw [interpret_transport σ G n a, interpret_transport σ G n b]

/-- One-level membership is preserved and reflected by concrete
interpretation, not merely by a syntactic active-child relation. -/
theorem membership_transport (σ : P ≃ P) (G : P → Prop)
    (n : Nat) (a : Name P n) (b : Name P (n + 1)) :
    interpret n (transported σ G) (act σ n a) ∈
        interpret (n + 1) (transported σ G) (act σ (n + 1) b) ↔
      interpret n G a ∈ interpret (n + 1) G b := by
  rw [interpret_transport σ G n a,
      interpret_transport σ G (n + 1) b]

/-- The equivalence is literal equality of the recursively interpreted
values; there is no choice of name representatives or quotient involved. -/
theorem interpretation_equivariant (σ : P ≃ P) (G : P → Prop)
    (n : Nat) (t : Name P n) :
    interpret n (transported σ G) ((nameEquiv σ n) t) =
      interpret n G t :=
  interpret_transport σ G n t

end Boffa.FiniteNameInterpretation
