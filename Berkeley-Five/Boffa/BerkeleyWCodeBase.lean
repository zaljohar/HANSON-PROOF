import Boffa.InternalRankedRecords

/-! Section 4. The interface for the two internal coding rules on tagged tuples.
All variables, including finite sequences and permutations, live in the ground model. -/
namespace Berkeley.WCode

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalUnboundedFunctions InternalFiniteSequences InternalTupleTransport
  InternalDisplacement InternalSequenceOrder SequenceCompactness

variable {W : Type} {E : W → W → Prop}

def Moves (hz : ZFModel E) (g x x' : W) : Prop :=
  ∃ B a a', x = orderedPair hz B a ∧ x' = orderedPair hz B a' ∧ TupleImage E g a a'

def Invariant (hz : ZFModel E) (I R T A B p : W) : Prop :=
  ∀ g, Automorphism E I R T g → ∀ x x' y y',
    E x A → E x' A → E y B → E y' B →
    Moves hz g x x' → Moves hz g y y' → (Rel E p y x ↔ Rel E p y' x')

structure Rules (hz : ZFModel E) (I R T A B u q : W) : Prop where
  encode : Invariant hz I R T A B u
  decode : Invariant hz I R T A B q
  separates : ∀ y z, E y B → E z B → (∀ x, E x A → (Rel E u y x ↔ Rel E u z x)) → y = z
  covers : ∀ Y c, Subset E Y A → IsFiniteSequence E c I →
    (∀ g, Automorphism E I R T g → (∀ i x, Rel E c i x → Rel E g x x) →
      ∀ x x', E x Y → E x' A → Moves hz g x x' → E x' Y) →
    ∃ y, E y B ∧ ∀ x, E x A → (E x Y ↔ Rel E q y x)

structure Family (hz : ZFModel E) (S D I R T X : W) : Prop where
  fn : IsFunctionOn E X S
  bounded : ∀ s A, Rel E X s A → Subset E A D
  shaped : ∀ s A x, Rel E X s A → E x A → ∃ B a, x = orderedPair hz B a ∧ IsFiniteSequence E a I
  act : ∀ s A x g, Rel E X s A → E x A → Automorphism E I R T g →
    ∃ x', E x' A ∧ Moves hz g x x'
  rules : ∀ s t A B, Rel E X s A → Rel E X t B → Tail E hz s t →
    ∃ u q, Rules hz I R T A B u q

end Berkeley.WCode
