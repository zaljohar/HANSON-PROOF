import Boffa.BerkeleyWNamesVertices

/-! The same tagged-pair operation is used twice. It carries indices
unchanged when copying a tuple, then carries the ground tag unchanged
when copying the entire point. -/

namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalCheckNames InternalNameOperations InternalSetNames
  InternalOmega InternalFiniteSets InternalCardinalProducts GroundPoset GroundNameMap ForcingSymmetry

noncomputable section
variable {M : Type} {E : M → M → Prop} (d : Symmetric.System E)
  {A : M} (τ : Domain E A → d.A)

def Tagged (hz : ZFModel E) (A x : M) : Prop :=
  ∃ n, ∃ a : Domain E A, x = orderedPair hz n a.val

def tagged (x : M) (hx : Tagged d.zf A x) : d.A :=
  d.opName (checked d hx.choose) (τ hx.choose_spec.choose)

theorem tagged_eq {x : M} (hx : Tagged d.zf A x) (n : M) (a : Domain E A)
    (e : x = orderedPair d.zf n a.val) :
    tagged d τ x hx = d.opName (checked d n) (τ a) := by
  obtain ⟨hn,ha⟩ := (orderedPair_eq_iff d.zf _ _ _ _).mp (hx.choose_spec.choose_spec.symm.trans e)
  rw [tagged,show hx.choose_spec.choose = a from Subtype.ext ha,hn]

theorem tagged_injective (inj : Function.Injective (fun a => d.cl (τ a)))
    {x y} {hx : Tagged d.zf A x} {hy : Tagged d.zf A y}
    (h : d.cl (tagged d τ x hx) = d.cl (tagged d τ y hy)) : x = y := by
  rw [tagged,tagged,d.opName_value,d.opName_value,orderedPair_eq_iff d.zfModel] at h
  exact hx.choose_spec.choose_spec.trans ((congrArg₂ (orderedPair d.zf) (d.old_injective h.1)
    (congrArg Subtype.val (inj h.2))).trans hy.choose_spec.choose_spec.symm)

theorem tagged_action {F : Symmetry d.full} (hF : F ∈ d.group)
    {x y} (hx : Tagged d.zf A x) (hy : Tagged d.zf A y)
    (n : M) (a b : Domain E A) (e : x = orderedPair d.zf n a.val)
    (e' : y = orderedPair d.zf n b.val) (h : (d.perm F hF).names (τ a) = τ b) :
    (d.perm F hF).names (tagged d τ x hx) = tagged d τ y hy := by
  have hc : (d.perm F hF).names (checked d n) = checked d n := Subtype.ext (d.fixes_check _ hF n)
  rw [tagged_eq d τ hx _ _ e,tagged_eq d τ hy _ _ e']
  apply Subtype.ext
  change F.names (d.opName _ _).val = _
  rw [d.opName_action F hF,hc,h]

def tagTest : Formula 5 :=
  ((orderedPairAt 4 3 2).and ((checkAt 3 1 6).and
    ((relAt 8 2 0).and (orderedPairCodeAt 5 1 0 7)))).exists_.exists_.exists_.exists_

def taggedMap (m : DefinableNames d.code τ) {D : M}
    (ht : ∀ x, E x D → Tagged d.zf A x) :
    DefinableNames d.code (fun x : Domain E D => tagged d τ x.val (ht _ x.property)) where
  arity := 3
  graph := tagTest
  params := extend d.top.val (params2 (singleton d.zf d.top.val) (nameGraph d m))
  graph_iff x c := by
    simp only [tagTest,realize_exists,realize_and,realize_orderedPairAt,realize_checkAt,
      realize_relAt,realize_orderedPairCodeAt,isOrderedPair_iff d.zf,isCheck_iff_eq d.zf,
      isOrderedPairCode_iff_eq d.zf]
    change (∃ n a p q, x.val = orderedPair d.zf n a ∧ p = check d.zf d.top.val n ∧
      Rel E (nameGraph d m) a q ∧ c = orderedPairCode d.zf (singleton d.zf d.top.val) p q) ↔ _
    obtain ⟨n,a,e⟩ := ht x.val x.property
    rw [tagged_eq d τ (ht _ x.property) n a e,d.opName_code]
    constructor
    · rintro ⟨k,b,p,q,h,rfl,hq,hc⟩
      obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf _ _ _ _).mp (e.symm.trans h)
      rw [(nameGraph_spec d m a q).mp hq] at hc
      exact hc
    · intro hc
      exact ⟨_,_,_,_,e,rfl,(nameGraph_spec d m a _).mpr rfl,hc⟩

end
end Berkeley.WNames
