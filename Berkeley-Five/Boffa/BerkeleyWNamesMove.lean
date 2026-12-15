import Boffa.BerkeleyWNamesData
import Boffa.BerkeleyWGroupMove

namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  GroundPoset ForcingSymmetry WForce

variable {M : Type} {E : M → M → Prop} {hz : ZFModel E} {d : Diagram hz}

theorem entry_empty (hz : ZFModel E) (i n y : M) : ¬ Entry E (empty hz) i n y := by
  rintro ⟨a,z,t,T,v,h,hz',_⟩
  obtain rfl := (isOrderedPair_iff hz _ _ _).mp hz'
  exact code_ne hz a t T ((isOrderedPair_iff hz _ _ _).mp h).symm

theorem entry_move {C p q : M} (h : WGroup.Move hz d C p q) (i j n y : M)
    (hij : Rel E C i j) : Entry E p i n y ↔ Entry E q j n y := by
  rcases h with ⟨rfl,rfl⟩ | ⟨a,t,T,b,s,U,f,rfl,rfl,_,_,_,hf,hs,_⟩
  · exact iff_of_false (entry_empty hz _ _ _) (entry_empty hz _ _ _)
  rw [WForce.code,WForce.code,entry_code,entry_code]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨w,hw,hvw⟩ := hs.forward hv
    exact ⟨w,hw,(hf v w hvw i j y hij).mp he⟩
  · rintro ⟨w,hw,he⟩
    obtain ⟨v,hv,hvw⟩ := hs.backward hw
    exact ⟨v,hv,(hf v w hvw i j y hij).mpr he⟩

theorem lift_of_move {s : Symmetric.System E} {I R B : M} {F : Symmetry s.full}
    {C g : M} (ho : WGroup.Over s.zf I R B C g)
    (hf : ∀ b, s.small b → (s.fixes F b ↔ WGroup.Fix E C b))
    (hp : ∀ p : Condition s.S, WGroup.Move hz d C p.val (F.condition p).val) :
    Lift s I R B F C g :=
  ⟨ho,hf,fun p => entry_move (hp p)⟩

end Berkeley.WNames
