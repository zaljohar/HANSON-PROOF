import Boffa.BerkeleyWNamesBase
import Boffa.BerkeleyWCollect
import Boffa.BerkeleyWGroup
import Boffa.BerkeleyWCodeBase

/-! The canonical assignment on the tagged tuples of §§6–7. -/
namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalFiniteSequences GroundPoset GroundNameMap ForcingSymmetry
variable {M : Type} {E : M → M → Prop}

def Shape (hz : ZFModel E) (I x : M) : Prop :=
  ∃ B a, x = orderedPair hz B a ∧ IsFiniteSequence E a I

structure Lift (d : Symmetric.System E) (I R B : M)
    (F : Symmetry d.full) (C g : M) : Prop where
  over : WGroup.Over d.zf I R B C g
  fixed : ∀ b, d.small b → (d.fixes F b ↔ WGroup.Fix E C b)
  entry : ∀ (p : Condition d.S) i j n y, Rel E C i j →
    (Entry E p.val i n y ↔ Entry E (F.condition p).val j n y)

structure Action (d : Symmetric.System E) (I R B : M) : Prop where
  small : ∀ b, d.small b ↔ WGroup.Small d.zf I b
  lifts : ∀ F ∈ d.group, ∃ C g, Lift d I R B F C g

structure Copies (d : Symmetric.System E) (I R B : M) where
  copy : ∀ x, Shape d.zf I x → d.A
  injective : ∀ {x y hx hy}, d.cl (copy x hx) = d.cl (copy y hy) → x = y
  action : ∀ F (hF : F ∈ d.group) C g, Lift d I R B F C g → ∀ x y hx hy,
    WCode.Moves d.zf g x y → (d.perm F hF).names (copy x hx) = copy y hy
  definable : ∀ {D} (h : ∀ x, E x D → Shape d.zf I x),
    DefinableNames d.code (fun x : Domain E D => copy x.val (h _ x.property))

end Berkeley.WNames
