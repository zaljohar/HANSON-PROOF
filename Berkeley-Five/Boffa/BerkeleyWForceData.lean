import Boffa.BerkeleyInternalDecision
/-! The indexed ground carriers of the forcing of §6. -/
namespace Berkeley.WForce
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalFreeUltrafilter

universe u
variable {M : Type u} {E : M → M → Prop}

structure Map (E : M → M → Prop) (K U L V f : M) : Prop where
  fn : IsFunction E f K L
  onto : ∀ y, E y L → ∃ x, Rel E f x y
  marginal : ∀ A B, Subset E B L →
    (∀ x, E x A ↔ E x K ∧ ∃ y, Rel E f x y ∧ E y B) → (E A U ↔ E B V)

/-- A code `a` in `O` specifies a nonempty finite set of coordinates and its order.
`sub a b` reads “the order a extends the order b”. -/
structure Diagram (hz : ZFModel E) where
  O : M
  Dom : M → M
  K : M → M
  U : M → M
  f : M → M → M
  sub : M → M → Prop
  DC : M
  KC : M
  UC : M
  fC : M
  r : M
  baseD : ∀ a, E a O → ∀ X, Rel E DC a X ↔ X = Dom a
  baseK : ∀ a, E a O → ∀ X, Rel E KC a X ↔ X = K a
  baseU : ∀ a, E a O → ∀ X, Rel E UC a X ↔ X = U a
  order : ∀ a b, E a O → E b O → (Rel E r a b ↔ sub a b)
  fSpec : ∀ a b, E a O → E b O → sub a b → ∀ g, Rel E fC (orderedPair hz a b) g ↔ g = f a b
  proper : ∀ a, E a O → Proper E (K a) (fun x => E x (U a))
  project : ∀ a b, E a O → E b O → sub a b → Map E (K a) (U a) (K b) (U b) (f a b)
  subRefl : ∀ a, E a O → sub a a
  subTrans : ∀ a b c, E a O → E b O → E c O → sub a b → sub b c → sub a c
  id : ∀ a, E a O → ∀ x, E x (K a) → Rel E (f a a) x x
  comp : ∀ a b c, E a O → E b O → E c O → sub a b → sub b c → ∀ x y z,
    Rel E (f a b) x y → Rel E (f b c) y z → Rel E (f a c) x z

end Berkeley.WForce
