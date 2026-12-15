import Boffa.InternalManuscriptAction
import Boffa.InternalCopiedGraph
import Boffa.InternalRowEnumeration

namespace Boffa.InternalManuscriptAction
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalNameAssignments InternalFullNameDecisions InternalGlobalNameActionSpec
  InternalChoice InternalRankReservoir InternalTripleForcing InternalGenericRows
  InternalGenericVertices InternalBitNames GenericQuotient InternalNoNewSubsets

universe u
variable {M : Type u} {E : M → M → Prop} {hZF : ZFModel E} {hAC : Choice E}
  {I C F : M} {π : M ≃ M}
local notation "K" => kappa hZF hAC
local notation "S" => InternalManuscriptDecisions.forcing hZF hAC I
local notation "P" => GroundPoset.Poset.carrier (InternalManuscriptDecisions.forcing hZF hAC I)

def MovesRow (hZF : ZFModel E) (hAC : Choice E) (C x i y j : M) : Prop :=
  ∀ ξ, E ξ (kappa hZF hAC) → Rel E C (triple hZF x i ξ) (triple hZF y j ξ)

def MovesVertex (hZF : ZFModel E) (hAC : Choice E) (C x y : M) : Prop :=
  (∀ i, E i (kappa hZF hAC) → ∃ j, E j (kappa hZF hAC) ∧ MovesRow hZF hAC C x i y j) ∧
  (∀ j, E j (kappa hZF hAC) → ∃ i, E i (kappa hZF hAC) ∧ MovesRow hZF hAC C x i y j)

theorem Lift.row (l : Lift hZF hAC I C F π) {x i y j : M}
    (hm : MovesRow hZF hAC C x i y j) :
    act hZF P F (rowName hZF hAC I x i).val = (rowName hZF hAC I y j).val := by
  have f := InternalNameAssignments.action hZF l.sym.perm
  have hn := (rowName hZF hAC I x i).property
  apply name_ext hZF (f.1 _ hn) (rowName hZF hAC I y j).property
  intro a p
  rw [f.2 _ hn,rel_rowName hZF hAC I y j]
  constructor
  · rintro ⟨b,q,hb,rfl,rfl⟩
    obtain ⟨hq,ξ,hξ,rfl,hbit⟩ := (rel_rowName hZF hAC I x i b q).mp hb
    exact ⟨l.sym.perm.1 q hq,ξ,hξ,(l.check ξ).symm,(l.bit hq (hm ξ hξ) _).mpr hbit⟩
  · rintro ⟨hp,ξ,hξ,rfl,hbit⟩
    have hq := l.sym.back p hp
    have hh := l.bit hq (hm ξ hξ) (one hZF)
    rw [π.apply_symm_apply] at hh
    exact ⟨_,π.symm p,(rel_rowName hZF hAC I x i _ _).mpr ⟨hq,ξ,hξ,rfl,hh.mp hbit⟩,
      (l.check ξ).symm,(π.apply_symm_apply p).symm⟩

theorem Lift.vertex (l : Lift hZF hAC I C F π) {x y : M}
    (hm : MovesVertex hZF hAC C x y) :
    act hZF P F (vertexName hZF hAC I x).val = (vertexName hZF hAC I y).val := by
  have f := InternalNameAssignments.action hZF l.sym.perm
  have hn := (vertexName hZF hAC I x).property
  apply name_ext hZF (f.1 _ hn) (vertexName hZF hAC I y).property
  intro a p
  rw [f.2 _ hn,rel_vertexName hZF hAC I y]
  constructor
  · rintro ⟨b,q,hb,rfl,rfl⟩
    obtain ⟨hq,i,hi,rfl⟩ := (rel_vertexName hZF hAC I x b q).mp hb
    obtain ⟨j,hj,hij⟩ := hm.1 i hi
    exact ⟨l.sym.perm.1 q hq,j,hj,(l.row hij).symm⟩
  · rintro ⟨hp,j,hj,rfl⟩
    obtain ⟨i,hi,hij⟩ := hm.2 j hj
    exact ⟨_,π.symm p,(rel_vertexName hZF hAC I x _ _).mpr ⟨l.sym.back p hp,i,hi,rfl⟩,
      (l.row hij).symm,(π.apply_symm_apply p).symm⟩

variable (l : Lift hZF hAC I C F π) (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

theorem Lift.generic (l : Lift hZF hAC I C F π) (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic S G) :
    GroundPoset.Generic S (ForcingSymmetry.transport l.action G) :=
  GroundGenericTransport.generic_transport hG hZF _ (definable S (order_representation hZF hAC I) l.sym)

local notation "J" => ForcingSymmetry.quotientEquiv (Lift.action l) G (GroundPoset.Generic.filter hG)
local notation "T" => ForcingSymmetry.transport (Lift.action l) G

theorem map_class (a b : Name hZF hAC I) (h : act hZF P F a.val = b.val) :
    J (nameClass (atomic hZF hAC I) G hG.filter a) =
      nameClass (atomic hZF hAC I) T (l.generic G hG).filter b := by
  have he : l.action.names a = b := Subtype.ext h
  exact congrArg (nameClass (atomic hZF hAC I) T (l.generic G hG).filter) he

theorem map_old (x : M) :
    J (embedding hZF hAC I G hG x) = embedding hZF hAC I T (l.generic G hG) x :=
  map_class l G hG _ _ (l.check x)

theorem map_row {x i y j : M} (h : MovesRow hZF hAC C x i y j) :
    J (InternalGenericRows.row hZF hAC I G hG x i) =
      InternalGenericRows.row hZF hAC I T (l.generic G hG) y j :=
  map_class l G hG _ _ (l.row h)

theorem map_vertex {x y : M} (h : MovesVertex hZF hAC C x y) :
    J (InternalGenericVertices.vertex hZF hAC I G hG x) =
      InternalGenericVertices.vertex hZF hAC I T (l.generic G hG) y :=
  map_class l G hG _ _ (l.vertex h)

end Boffa.InternalManuscriptAction
