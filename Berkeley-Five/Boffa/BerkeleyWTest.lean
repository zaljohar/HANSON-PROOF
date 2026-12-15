import Boffa.BerkeleyWFamily
import Boffa.BerkeleyTensor

/-! The formula on the forcing component with a fixed finite order.
The universal quantifier ranges over actual codes of global conditions. -/
namespace Berkeley
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalSetNameForcing InternalRelationOperations GroundNameMap Symmetric
  GroundPoset Support InternalOmega
variable {M : Type} {E : M → M → Prop}

theorem Tensor.Good.smaller {hz : ZFModel E} {D K U A : M}
    (h : Tensor.Good hz D K U) (hA : Subset E A D) : Tensor.Good hz A K U := by
  refine ⟨h.proper,?_⟩
  intro f hf
  have big : IsFunction E f K (power hz D) := by
    refine ⟨⟨?_,hf.1.2⟩,hf.2⟩
    intro z hz'
    obtain ⟨x,hx,y,hy,e⟩ := hf.1.1 z hz'
    exact ⟨x,hx,y,(mem_power hz _ _).mpr (fun i hi =>
      hA _ ((mem_power hz _ _).mp hy i hi)),e⟩
  obtain ⟨c,Y,_,hY,he⟩ := h.homogeneous f big
  obtain ⟨x,hx⟩ := h.proper.nonempty _ hY
  exact ⟨c,Y,(rel_typed hz hf.1.1 (he x hx)).2,hY,he⟩

namespace WTest
def testFormula : Formula 8 :=
  ((orderedPairAt 1 4 2).and ((relAt 7 3 0).and
    (.all (.all (.implies (.and (.member 1 7) (.and (relAt 11 1 0) (relAt 8 0 3)))
      (InternalSetNameForcing.memberAt 1 2 10 7 8)))))).exists_.exists_

variable (d : System E) {Q : Type} [Preorder Q]
  (π : Projection (Condition d.S) Q) (ι : Q → Condition d.S)
  (hle : ∀ q r, ι q ≤ ι r ↔ q ≤ r) (k : M)
  (hk : ∀ p : Condition d.S, ∀ u, Rel E k p.val u ↔ π.active p ∧ u = (ι (π.project p)).val)
  {A : M} {τ : Domain E A → d.A} (z : d.A)

def env (k a f : M) : Fin 6 → M :=
  extend a (extend d.S.carrier (extend d.r (extend f (params2 (d.code z) k))))

include hle hk in
theorem formula (hτ : DefinableNames d.code τ) (a : M) :
    ∃ (n : ℕ) (φ : Formula (n+2)) (e : Fin n → M),
      ∀ t T (q : Q), (ι q).val = orderedPair d.zf a (orderedPair d.zf t T) →
        ∀ x : Domain E A, π.test d.restricted τ z q x ↔
          Realize E φ (extend (orderedPair d.zf t T) (extend x.val e)) := by
  obtain ⟨f,hf⟩ := d.name_table hτ
  refine ⟨6,testFormula,env d z k a f,?_⟩
  intro t T q he x
  simp only [testFormula,realize_exists,realize_and,realize_orderedPairAt,
    realize_relAt,Realize,realize_memberAt,isOrderedPair_iff d.zf]
  change _ ↔ ∃ y v, y = orderedPair d.zf a (orderedPair d.zf t T) ∧
    Rel E f x.val v ∧ ∀ p u, E p d.S.carrier ∧ Rel E k p u ∧ Rel E d.r u y →
      Member E d.S.carrier d.r p v (d.code z)
  rw [← he]
  have read (p : Condition d.S) : d.restricted.member p (τ x) z ↔
      Member E d.S.carrier d.r p.val (d.code (τ x)) (d.code z) :=
    atomic_member_iff d.zf d.S d.r d.order p (τ x).val z.val
  constructor
  · intro h
    refine ⟨_,_,rfl,(hf x _).mpr rfl,?_⟩
    rintro p u ⟨hp,hpu,huq⟩
    obtain ⟨ha,rfl⟩ := (hk ⟨p,hp⟩ u).mp hpu
    exact (read ⟨p,hp⟩).mp (h _ ha ((hle _ _).mp ((d.order _ _).mp huq)))
  · rintro ⟨y,v,rfl,hv,h⟩ p ha hq
    rw [(hf x v).mp hv] at h
    exact (read p).mpr (h _ _ ⟨p.property,(hk p _).mpr ⟨ha,rfl⟩,
      (d.order _ _).mpr ((hle _ _).mpr hq)⟩)

end WTest
end Berkeley
