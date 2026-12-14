import Boffa.InternalRelationOperations

/-!
# Actual internal product injections

The product of two ground functions is a ground graph constructed by
Separation in the product of its source and target carriers. Its defining
formula quantifies the four components of its input and output pair codes.
Functionality and injectivity follow from internal ordered-pair injectivity
and the corresponding properties of the supplied component graphs.

Composing this product map with a supplied injection from `D × D` into D
gives an actual injection from `I × β` into D. The existence of the three
input injections is explicit; no infinite-cardinal product theorem or
regularity assertion is assumed or claimed here.
-/

namespace Boffa.InternalProductInjections

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

def ProductRel (E : M → M → Prop) (f g z w : M) : Prop :=
  ∃ a b c d : M, IsOrderedPair E z a b ∧ IsOrderedPair E w c d ∧
    Rel E f a c ∧ Rel E g b d

/-- Slots `[sourcePair,targetPair,f,g]`. Under the four existential
binders the context is `[d,c,b,a,sourcePair,targetPair,f,g]`. -/
def productMapFormula : Formula 4 :=
  ((orderedPairAt 4 3 2).and
    ((orderedPairAt 5 1 0).and
      ((relAt 6 3 1).and (relAt 7 2 0)))).exists_.exists_.exists_.exists_

theorem realize_productMapFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E productMapFormula env ↔ ProductRel E (env 2) (env 3) (env 0) (env 1) := by
  simp only [productMapFormula, realize_exists, realize_and, realize_orderedPairAt,
    realize_relAt, ProductRel]
  rfl

theorem productRel_functional (hZF : ZFModel E) {f g : M}
    (hf : IsFunctional E f) (hg : IsFunctional E g) {z w v : M}
    (hzw : ProductRel E f g z w) (hzv : ProductRel E f g z v) : w = v := by
  obtain ⟨a, b, c, d, hz, hw, hac, hbd⟩ := hzw
  obtain ⟨a', b', c', d', hz', hv, hac', hbd'⟩ := hzv
  have hpair : orderedPair hZF a b = orderedPair hZF a' b' :=
    ((isOrderedPair_iff hZF z a b).mp hz).symm.trans
      ((isOrderedPair_iff hZF z a' b').mp hz')
  obtain ⟨haa, hbb⟩ := (orderedPair_eq_iff hZF a b a' b').mp hpair
  subst a'
  subst b'
  have hcc := hf a c c' hac hac'
  have hdd := hg b d d' hbd hbd'
  subst c'
  subst d'
  exact ((isOrderedPair_iff hZF w c d).mp hw).trans
    ((isOrderedPair_iff hZF v c d).mp hv).symm

theorem productRel_total (hZF : ZFModel E) {f g A B C D : M}
    (hf : IsFunction E f A C) (hg : IsFunction E g B D) (z : M)
    (hz : E z (product hZF A B)) :
    ∃ w : M, E w (product hZF C D) ∧ ProductRel E f g z w := by
  obtain ⟨a, ha, b, hb, hzpair⟩ := (mem_product hZF z A B).mp hz
  obtain ⟨c, hac⟩ := hf.2 a ha
  obtain ⟨d, hbd⟩ := hg.2 b hb
  have hc := (rel_typed hZF hf.1.1 hac).2
  have hd := (rel_typed hZF hg.1.1 hbd).2
  refine ⟨orderedPair hZF c d, (mem_product hZF _ C D).mpr ⟨c, hc, d, hd, rfl⟩,
    a, b, c, d, ?_, ?_, hac, hbd⟩
  · exact (isOrderedPair_iff hZF z a b).mpr hzpair
  · exact (isOrderedPair_iff hZF _ c d).mpr rfl

theorem productRel_injective (hZF : ZFModel E) {f g A B C D : M}
    (hf : IsInjection E f A C) (hg : IsInjection E g B D) {z v w : M}
    (hzw : ProductRel E f g z w) (hvw : ProductRel E f g v w) : z = v := by
  obtain ⟨a, b, c, d, hz, hw, hac, hbd⟩ := hzw
  obtain ⟨a', b', c', d', hv, hw', hac', hbd'⟩ := hvw
  have hpair : orderedPair hZF c d = orderedPair hZF c' d' :=
    ((isOrderedPair_iff hZF w c d).mp hw).symm.trans
      ((isOrderedPair_iff hZF w c' d').mp hw')
  obtain ⟨hcc, hdd⟩ := (orderedPair_eq_iff hZF c d c' d').mp hpair
  subst c'
  subst d'
  have haa := hf.2 a a' c hac hac'
  have hbb := hg.2 b b' d hbd hbd'
  subst a'
  subst b'
  exact ((isOrderedPair_iff hZF z a b).mp hz).trans
    ((isOrderedPair_iff hZF v a b).mp hv).symm

/-- The actual graph of the product map is selected from a ground product
by the explicit pure-membership formula above. -/
noncomputable def productMap (hZF : ZFModel E) (f g A B C D : M) : M :=
  graph hZF productMapFormula (params2 f g) (product hZF A B) (product hZF C D)

theorem productMap_relation (hZF : ZFModel E) (f g A B C D : M) :
    IsRelation E (productMap hZF f g A B C D) (product hZF A B) (product hZF C D) :=
  graph_relation hZF productMapFormula (params2 f g)
    (product hZF A B) (product hZF C D)

theorem rel_productMap (hZF : ZFModel E) (f g A B C D z w : M) :
    Rel E (productMap hZF f g A B C D) z w ↔
      E z (product hZF A B) ∧ E w (product hZF C D) ∧ ProductRel E f g z w := by
  rw [productMap, rel_graph]
  exact and_congr_right (fun _ => and_congr_right (fun _ => realize_productMapFormula E _))

theorem productMap_function (hZF : ZFModel E) {f g A B C D : M}
    (hf : IsFunction E f A C) (hg : IsFunction E g B D) :
    IsFunction E (productMap hZF f g A B C D) (product hZF A B) (product hZF C D) := by
  apply graph_function hZF productMapFormula (params2 f g)
    (product hZF A B) (product hZF C D)
  · intro z w v _ _ _ hzw hzv
    exact productRel_functional hZF hf.1.2 hg.1.2
      ((realize_productMapFormula E _).mp hzw)
      ((realize_productMapFormula E _).mp hzv)
  · intro z hz
    obtain ⟨w, hw, hzw⟩ := productRel_total hZF hf hg z hz
    exact ⟨w, hw, (realize_productMapFormula E _).mpr hzw⟩

theorem productMap_injection (hZF : ZFModel E) {f g A B C D : M}
    (hf : IsInjection E f A C) (hg : IsInjection E g B D) :
    IsInjection E (productMap hZF f g A B C D) (product hZF A B) (product hZF C D) := by
  refine ⟨productMap_function hZF hf.1 hg.1, ?_⟩
  intro z v w hzw hvw
  exact productRel_injective hZF hf hg
    ((rel_productMap hZF f g A B C D z w).mp hzw).2.2
    ((rel_productMap hZF f g A B C D v w).mp hvw).2.2

/-- The product map followed by the supplied square-coding injection.
Both stages are actual bounded Separation graphs inside the model. -/
noncomputable def productIntoCommon (hZF : ZFModel E) (f g h I β D : M) : M :=
  compose hZF (productMap hZF f g I β D D) h (product hZF I β) D

theorem productIntoCommon_injection (hZF : ZFModel E) {f g h I β D : M}
    (hI : IsInjection E f I D) (hβ : IsInjection E g β D)
    (hSquare : IsInjection E h (product hZF D D) D) :
    IsInjection E (productIntoCommon hZF f g h I β D) (product hZF I β) D :=
  injection_compose hZF (productMap_injection hZF hI hβ) hSquare

/-- Three explicitly supplied internal injections yield an actual
injection of the product into the common bound. -/
theorem product_into_common (hZF : ZFModel E) {f g h I β D : M}
    (hI : IsInjection E f I D) (hβ : IsInjection E g β D)
    (hSquare : IsInjection E h (product hZF D D) D) :
    ∃ e : M, IsInjection E e (product hZF I β) D :=
  ⟨productIntoCommon hZF f g h I β D, productIntoCommon_injection hZF hI hβ hSquare⟩

end Boffa.InternalProductInjections
