import Boffa.InternalFamilyChoice
import Boffa.InternalFamilyInjection
import Boffa.InternalProductInjections
import Boffa.InternalForcing

/-!
# Internal union conditions from explicit cardinal witnesses

The ordinary internal Choice axiom produces a ground family of domain
injections. The least-occurrence construction injects the union domain
into an actual internal product, and a supplied product injection reduces
that bound to a member of κ. Compatible families therefore have actual
union conditions and actual common stronger conditions.

For internally indexed chains of the constructed forcing poset, the final
theorem needs precisely the displayed ordinal and cardinal-arithmetic
witnesses: I∈κ, μ∈κ, every β∈κ internally injects into μ, and an actual
injection μ×μ into μ. The union-closure conclusion is proved, not supplied
as a field. Constructing these witnesses for the manuscript's particular
successor cardinal remains a separate obligation.

All families, union graphs, selecting functions, product maps, and composed
injections are ground objects. No union of an arbitrary external sequence
is asserted to belong to the ground model.
-/

namespace Boffa.InternalFamilyClosure

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalChoice InternalFamilyChoice InternalOrdinals
  InternalFunctionFamilies InternalFamilyInjection InternalProductInjections
  InternalForcing

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The identity graph is constructed by actual bounded Separation. -/
theorem exists_identity_injection (hZF : ZFModel E) (A : M) :
    ∃ e : M, IsInjection E e A A := by
  let φ : Formula 2 := Formula.equal 0 1
  refine ⟨graph hZF φ Fin.elim0 A A, ?_⟩
  apply graph_injection hZF φ Fin.elim0 A A
  · intro x y z _ _ _ hxy hxz
    change x = y at hxy
    change x = z at hxz
    exact hxy.symm.trans hxz
  · intro x hx
    exact ⟨x, hx, rfl⟩
  · intro x y z _ _ _ hxz hyz
    change x = z at hxz
    change y = z at hyz
    exact hxz.trans hyz.symm

theorem conditions_subset_partialFunctions (hZF : ZFModel E) (A B κ : M) :
    Subset E (conditions hZF A B κ) (allPartialFunctions hZF A B) := by
  intro p hp
  exact (mem_allPartialFunctions hZF p A B).mpr
    ((mem_conditions hZF p A B κ).mp hp).1

/-- The same actual condition-family graph is also a family of partial
functions; only its declared output bound is enlarged. -/
theorem condition_family_as_partial (hZF : ZFModel E) {F I A B κ : M}
    (hF : IsFunction E F I (conditions hZF A B κ)) :
    IsFunction E F I (allPartialFunctions hZF A B) := by
  refine ⟨⟨?_, hF.1.2⟩, hF.2⟩
  intro z hz
  obtain ⟨i, hi, p, hp, hpair⟩ := hF.1.1 z hz
  exact ⟨i, hi, p, conditions_subset_partialFunctions hZF A B κ p hp, hpair⟩

/-- A common bound for members of κ turns each actual condition's size
witness into an injection of its exact constructed domain into μ. -/
theorem condition_domain_injects_common (hZF : ZFModel E) {p A B κ μ : M}
    (hp : E p (conditions hZF A B κ))
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ) :
    ∃ e : M, IsInjection E e (domain hZF p A) μ := by
  obtain ⟨hpartial, d, hd, β, hβ, e, he⟩ := (mem_conditions hZF p A B κ).mp hp
  have hd_eq : d = domain hZF p A := domain_unique hZF hd (isDomain_domain hZF hpartial.1)
  subst d
  obtain ⟨g, hg⟩ := hcommon β hβ
  exact ⟨compose hZF e g (domain hZF p A) μ, injection_compose hZF he hg⟩

/-- Compatibility and actual cardinal witnesses produce an actual small
union graph. Internal Choice constructs the uniform injection family. -/
theorem familyUnion_small_of_bounds (hZF : ZFModel E) (hAC : Choice E)
    {F I A B κ β γ j : M} (hI : IsOrdinal E I)
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hcompatible : CompatibleFamily E F I)
    (hbounds : ∀ i p : M, E i I → Rel E F i p →
      ∃ e : M, IsInjection E e (domain hZF p A) β)
    (hproduct : IsInjection E j (product hZF I β) γ) (hγ : E γ κ) :
    IsSmallPartialFunction E (familyUnion hZF F A B) A B κ := by
  obtain ⟨H, hH, hInject⟩ := exists_injector_family hZF hAC hF hbounds
  obtain ⟨e, he⟩ := exists_familyUnion_domain_injection hZF hI hF hH hInject
  exact ⟨familyUnion_partialFunction hZF hF hcompatible,
    domain hZF (familyUnion hZF F A B) A, familyUnion_domain hZF hF,
    γ, hγ, compose hZF e j (domain hZF (familyUnion hZF F A B) A) γ,
    injection_compose hZF he hproduct⟩

/-- The constructed union is a common stronger condition for every
represented member of the family. -/
theorem exists_family_lowerBound_of_bounds (hZF : ZFModel E) (hAC : Choice E)
    {F I A B κ β γ j : M} (hI : IsOrdinal E I)
    (hF : IsFunction E F I (conditions hZF A B κ))
    (hcompatible : CompatibleFamily E F I)
    (hbounds : ∀ i p : M, E i I → Rel E F i p →
      ∃ e : M, IsInjection E e (domain hZF p A) β)
    (hproduct : IsInjection E j (product hZF I β) γ) (hγ : E γ κ) :
    ∃ q : Condition hZF A B κ,
      q.val = familyUnion hZF F A B ∧
        ∀ p : Condition hZF A B κ, (∃ i : M, E i I ∧ Rel E F i p.val) → q ≤ p := by
  have hpartial := condition_family_as_partial hZF hF
  have hsmall := familyUnion_small_of_bounds hZF hAC hI hpartial hcompatible
    hbounds hproduct hγ
  refine ⟨⟨familyUnion hZF F A B, (mem_conditions hZF _ A B κ).mpr hsmall⟩, rfl, ?_⟩
  intro p hp
  obtain ⟨i, _, hip⟩ := hp
  exact value_subset_familyUnion hZF hpartial hip

/-- The smallness of an internally short increasing chain's union is
derived from the explicit successor-cardinal arithmetic witnesses. In
particular no uniform family of size witnesses is assumed as an input. -/
theorem chain_union_small_of_cardinal_witnesses (hZF : ZFModel E) (hAC : Choice E)
    {F I A B κ μ s : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (hF : IsFunction E F I (conditions hZF A B κ))
    (hincreasing : IncreasingFamily E F I) :
    IsSmallPartialFunction E (familyUnion hZF F A B) A B κ := by
  have hIord := isOrdinal_of_mem hκ hI
  have hpartial := condition_family_as_partial hZF hF
  have hcompatible : CompatibleFamily E F I :=
    compatibleFamily_of_directed hZF hpartial
      (directedFamily_of_increasing hZF hIord hpartial hincreasing)
  have hbounds : ∀ i p : M, E i I → Rel E F i p →
      ∃ e : M, IsInjection E e (domain hZF p A) μ := by
    intro i p _ hip
    exact condition_domain_injects_common hZF (rel_typed hZF hF.1.1 hip).2 hcommon
  obtain ⟨iMap, hiMap⟩ := hcommon I hI
  obtain ⟨idMap, hidMap⟩ := exists_identity_injection hZF μ
  obtain ⟨j, hj⟩ := product_into_common hZF hiMap hidMap hsquare
  exact familyUnion_small_of_bounds hZF hAC hIord hpartial hcompatible hbounds hj hμ

/-- A genuine internal closure theorem for the actual condition poset:
an internally coded chain of length I∈κ has the actual union as a lower
bound, from the displayed ground ordinal/cardinal witnesses. -/
theorem exists_chain_lowerBound_of_cardinal_witnesses
    (hZF : ZFModel E) (hAC : Choice E) {F I A B κ μ s : M}
    (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (hF : IsFunction E F I (conditions hZF A B κ))
    (hincreasing : IncreasingFamily E F I) :
    ∃ q : Condition hZF A B κ,
      q.val = familyUnion hZF F A B ∧
        ∀ p : Condition hZF A B κ, (∃ i : M, E i I ∧ Rel E F i p.val) → q ≤ p := by
  have hsmall := chain_union_small_of_cardinal_witnesses hZF hAC hκ hI hμ
    hcommon hsquare hF hincreasing
  refine ⟨⟨familyUnion hZF F A B, (mem_conditions hZF _ A B κ).mpr hsmall⟩, rfl, ?_⟩
  intro p hp
  obtain ⟨i, _, hip⟩ := hp
  exact value_subset_familyUnion hZF (condition_family_as_partial hZF hF) hip

end Boffa.InternalFamilyClosure
