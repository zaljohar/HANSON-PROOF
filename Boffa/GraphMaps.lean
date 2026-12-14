import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Basic

/-! Common explicit interfaces for colored graph maps and finite patterns.
These definitions do not postulate existence of any automorphism.
-/

namespace Boffa.ColoredGraph

universe u v w
variable {V : Type u} {Color : Type v} {Index : Type w}

structure Automorphism (color : V → Color) (adj : V → V → Prop) where
  toEquiv : V ≃ V
  color_eq : ∀ x, color (toEquiv x) = color x
  adj_iff : ∀ x y, adj (toEquiv x) (toEquiv y) ↔ adj x y

instance {color : V → Color} {adj : V → V → Prop} :
    CoeFun (Automorphism color adj) (fun _ => V → V) :=
  ⟨fun g => g.toEquiv⟩

/-- Equal finite diagrams, allowing repeated entries. -/
structure SamePattern (color : V → Color) (adj : V → V → Prop)
    (a b : Index → V) : Prop where
  eq_iff : ∀ i j, a i = a j ↔ b i = b j
  color_eq : ∀ i, color (a i) = color (b i)
  adj_iff : ∀ i j, adj (a i) (a j) ↔ adj (b i) (b j)

end Boffa.ColoredGraph
