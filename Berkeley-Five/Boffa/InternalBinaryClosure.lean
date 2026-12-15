import Boffa.InternalFamilyClosure
import Boffa.InternalBitNames

/-!
# Actual binary compatibility from agreement of ground graphs

Two actual forcing conditions have a common stronger condition exactly
when their graphs agree on shared inputs, under the displayed internal
cardinal witnesses. The stronger condition is their actual binary union.

Both the two-index family of graphs and its two selected domain injectors
are explicitly coded by ground pairs. Thus this finite construction uses
ZF and the stated witnesses, without the internal Choice premise needed
for the general internally indexed family theorem. The witnesses μ∈κ,
two∈κ, injections of every β∈κ into μ, and an injection μ×μ into μ remain
explicit. No assertion that they follow for a particular cardinal is made.
-/

namespace Boffa.InternalBinaryClosure

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOrdinals InternalFunctionFamilies
  InternalFamilyInjection InternalFamilyChoice InternalProductInjections
  InternalFamilyClosure InternalForcing InternalBitNames

universe u
variable {M : Type u} {E : M → M → Prop}

theorem zero_mem_booleans (hZF : ZFModel E) : E (zero hZF) (booleans hZF) :=
  (mem_booleans hZF _).mpr (Or.inl rfl)

theorem one_mem_booleans (hZF : ZFModel E) : E (one hZF) (booleans hZF) :=
  (mem_booleans hZF _).mpr (Or.inr rfl)

theorem one_eq_succ_zero (hZF : ZFModel E) : one hZF = succ hZF (zero hZF) := by
  apply hZF.extensionality
  intro x
  rw [one, mem_singleton hZF, mem_succ hZF]
  constructor
  · exact fun h => Or.inr h
  · rintro (h | h)
    · exact False.elim (mem_empty hZF x h)
    · exact h

theorem booleans_eq_succ_one (hZF : ZFModel E) : booleans hZF = succ hZF (one hZF) := by
  apply hZF.extensionality
  intro x
  rw [mem_booleans hZF, mem_succ hZF, one, mem_singleton hZF]

theorem booleans_ordinal (hZF : ZFModel E) : IsOrdinal E (booleans hZF) := by
  rw [booleans_eq_succ_one hZF, one_eq_succ_zero hZF]
  exact isOrdinal_succ hZF (isOrdinal_succ hZF (isOrdinal_empty hZF))

/-- An actual ground graph with the two specified values at zero and one. -/
noncomputable def twoFamily (hZF : ZFModel E) (p q : M) : M :=
  pair hZF (orderedPair hZF (zero hZF) p) (orderedPair hZF (one hZF) q)

theorem rel_twoFamily (hZF : ZFModel E) (p q i r : M) :
    Rel E (twoFamily hZF p q) i r ↔
      (i = zero hZF ∧ r = p) ∨ (i = one hZF ∧ r = q) := by
  rw [rel_iff_mem_orderedPair hZF, twoFamily, mem_pair hZF]
  exact or_congr (orderedPair_eq_iff hZF i r (zero hZF) p)
    (orderedPair_eq_iff hZF i r (one hZF) q)

theorem rel_twoFamily_zero (hZF : ZFModel E) (p q : M) :
    Rel E (twoFamily hZF p q) (zero hZF) p :=
  (rel_twoFamily hZF p q _ _).mpr (Or.inl ⟨rfl, rfl⟩)

theorem rel_twoFamily_one (hZF : ZFModel E) (p q : M) :
    Rel E (twoFamily hZF p q) (one hZF) q :=
  (rel_twoFamily hZF p q _ _).mpr (Or.inr ⟨rfl, rfl⟩)

theorem twoFamily_function (hZF : ZFModel E) {p q C : M}
    (hp : E p C) (hq : E q C) :
    IsFunction E (twoFamily hZF p q) (booleans hZF) C := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z hz
    rcases (mem_pair hZF z _ _).mp hz with hz | hz
    · exact ⟨zero hZF, zero_mem_booleans hZF, p, hp,
        (isOrderedPair_iff hZF z (zero hZF) p).mpr hz⟩
    · exact ⟨one hZF, one_mem_booleans hZF, q, hq,
        (isOrderedPair_iff hZF z (one hZF) q).mpr hz⟩
  · intro i y z hiy hiz
    rcases (rel_twoFamily hZF p q i y).mp hiy with ⟨hi, hy⟩ | ⟨hi, hy⟩
    · rcases (rel_twoFamily hZF p q i z).mp hiz with ⟨_, hz⟩ | ⟨hi', _⟩
      · exact hy.trans hz.symm
      · exact False.elim (zero_ne_one hZF (hi.symm.trans hi'))
    · rcases (rel_twoFamily hZF p q i z).mp hiz with ⟨hi', _⟩ | ⟨_, hz⟩
      · exact False.elim (zero_ne_one hZF (hi'.symm.trans hi))
      · exact hy.trans hz.symm
  · intro i hi
    rcases (mem_booleans hZF i).mp hi with rfl | rfl
    · exact ⟨p, rel_twoFamily_zero hZF p q⟩
    · exact ⟨q, rel_twoFamily_one hZF p q⟩

theorem twoConditionFamily_function (hZF : ZFModel E) {A B κ : M}
    (p q : Condition hZF A B κ) :
    IsFunction E (twoFamily hZF p.val q.val) (booleans hZF) (conditions hZF A B κ) :=
  twoFamily_function hZF p.property q.property

/-- Agreement refers only to the actual internal graph relations. -/
def Agree (E : M → M → Prop) (p q : M) : Prop :=
  ∀ x y z : M, Rel E p x y → Rel E q x z → y = z

theorem compatible_twoFamily (hZF : ZFModel E) {p q A B : M}
    (hp : IsPartialFunction E p A B) (hq : IsPartialFunction E q A B)
    (hagree : Agree E p q) :
    CompatibleFamily E (twoFamily hZF p q) (booleans hZF) := by
  intro i j r s _ _ hir hjs x y z hr hs
  rcases (rel_twoFamily hZF p q i r).mp hir with ⟨_, hrp⟩ | ⟨_, hrq⟩
  · subst r
    rcases (rel_twoFamily hZF p q j s).mp hjs with ⟨_, hsp⟩ | ⟨_, hsq⟩
    · subst s
      exact hp.2 x y z hr hs
    · subst s
      exact hagree x y z hr hs
  · subst r
    rcases (rel_twoFamily hZF p q j s).mp hjs with ⟨_, hsp⟩ | ⟨_, hsq⟩
    · subst s
      exact (hagree x z y hs hr).symm
    · subst s
      exact hq.2 x y z hr hs

theorem compatible_twoFamily_iff (hZF : ZFModel E) {p q A B : M}
    (hp : IsPartialFunction E p A B) (hq : IsPartialFunction E q A B) :
    CompatibleFamily E (twoFamily hZF p q) (booleans hZF) ↔ Agree E p q := by
  constructor
  · intro h
    exact h (zero hZF) (one hZF) p q (zero_mem_booleans hZF) (one_mem_booleans hZF)
      (rel_twoFamily_zero hZF p q) (rel_twoFamily_one hZF p q)
  · exact compatible_twoFamily hZF hp hq

/-- The general actual indexed-union construction reduces exactly to the
actual binary union for the explicitly coded two-index family. -/
theorem familyUnion_twoFamily (hZF : ZFModel E) {p q A B : M}
    (hp : IsPartialFunction E p A B) (hq : IsPartialFunction E q A B) :
    familyUnion hZF (twoFamily hZF p q) A B = binaryUnion hZF p q := by
  have hF := twoFamily_function hZF
    ((mem_allPartialFunctions hZF p A B).mpr hp)
    ((mem_allPartialFunctions hZF q A B).mpr hq)
  apply hZF.extensionality
  intro z
  rw [mem_familyUnion hZF hF, mem_binaryUnion hZF]
  constructor
  · rintro ⟨i, _, r, hir, hz⟩
    rcases (rel_twoFamily hZF p q i r).mp hir with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨zero hZF, zero_mem_booleans hZF, p, rel_twoFamily_zero hZF p q, hz⟩
    · exact ⟨one hZF, one_mem_booleans hZF, q, rel_twoFamily_one hZF p q, hz⟩

/-- Two separately supplied injections are coded as an actual injector
family; finite witness selection needs no internal Choice axiom. -/
theorem twoFamily_injectors (hZF : ZFModel E) {p q e f A μ : M}
    (he : IsInjection E e (domain hZF p A) μ)
    (hf : IsInjection E f (domain hZF q A) μ) :
    IsFunction E (twoFamily hZF e f) (booleans hZF) (allPartialFunctions hZF A μ) ∧
      ∀ i r t : M, E i (booleans hZF) → Rel E (twoFamily hZF p q) i r →
        Rel E (twoFamily hZF e f) i t → IsInjection E t (domain hZF r A) μ := by
  refine ⟨twoFamily_function hZF
    (injection_on_domain_mem_allPartialFunctions hZF he)
    (injection_on_domain_mem_allPartialFunctions hZF hf), ?_⟩
  intro i r t _ hir hit
  rcases (rel_twoFamily hZF p q i r).mp hir with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · rcases (rel_twoFamily hZF e f i t).mp hit with ⟨_, rfl⟩ | ⟨hi', rfl⟩
    · exact he
    · exact False.elim (zero_ne_one hZF (hi.symm.trans hi'))
  · rcases (rel_twoFamily hZF e f i t).mp hit with ⟨hi', rfl⟩ | ⟨_, rfl⟩
    · exact False.elim (zero_ne_one hZF (hi'.symm.trans hi))
    · exact hf

/-- Actual binary-union smallness from the displayed ground cardinal
witnesses. Both injection witnesses are assembled into an actual finite
family, so no additional internal Choice premise is used. -/
theorem binaryUnion_small_of_cardinal_witnesses (hZF : ZFModel E)
    {A B κ μ s : M} (hμ : E μ κ) (htwo : E (booleans hZF) κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (p q : Condition hZF A B κ) (hagree : Agree E p.val q.val) :
    IsSmallPartialFunction E (binaryUnion hZF p.val q.val) A B κ := by
  have hp := condition_partial hZF p
  have hq := condition_partial hZF q
  have hF := condition_family_as_partial hZF (twoConditionFamily_function hZF p q)
  obtain ⟨e, he⟩ := condition_domain_injects_common hZF p.property hcommon
  obtain ⟨f, hf⟩ := condition_domain_injects_common hZF q.property hcommon
  obtain ⟨hH, hInject⟩ := twoFamily_injectors hZF he hf
  obtain ⟨u, hu⟩ := exists_familyUnion_domain_injection hZF (booleans_ordinal hZF)
    hF hH hInject
  obtain ⟨iMap, hiMap⟩ := hcommon (booleans hZF) htwo
  obtain ⟨idMap, hidMap⟩ := exists_identity_injection hZF μ
  obtain ⟨j, hj⟩ := product_into_common hZF hiMap hidMap hsquare
  have hsmall : IsSmallPartialFunction E
      (familyUnion hZF (twoFamily hZF p.val q.val) A B) A B κ :=
    ⟨familyUnion_partialFunction hZF hF (compatible_twoFamily hZF hp hq hagree),
      domain hZF (familyUnion hZF (twoFamily hZF p.val q.val) A B) A,
      familyUnion_domain hZF hF, μ, hμ,
      compose hZF u j (domain hZF (familyUnion hZF (twoFamily hZF p.val q.val) A B) A) μ,
      injection_compose hZF hu hj⟩
  simpa only [familyUnion_twoFamily hZF hp hq] using hsmall

/-- The witness is concretely the actual binary union of the two graphs. -/
theorem exists_binaryUnion_condition (hZF : ZFModel E)
    {A B κ μ s : M} (hμ : E μ κ) (htwo : E (booleans hZF) κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (p q : Condition hZF A B κ) (hagree : Agree E p.val q.val) :
    ∃ r : Condition hZF A B κ,
      r.val = binaryUnion hZF p.val q.val ∧ r ≤ p ∧ r ≤ q := by
  have hsmall := binaryUnion_small_of_cardinal_witnesses hZF hμ htwo hcommon hsquare p q hagree
  refine ⟨⟨binaryUnion hZF p.val q.val, (mem_conditions hZF _ A B κ).mpr hsmall⟩,
    rfl, ?_, ?_⟩
  · exact subset_binaryUnion_left hZF p.val q.val
  · exact subset_binaryUnion_right hZF p.val q.val

/-- Any common stronger actual function forces agreement, independently
of cardinal hypotheses. -/
theorem agree_of_common_extension (hZF : ZFModel E) {A B κ : M}
    {p q r : Condition hZF A B κ} (hrp : r ≤ p) (hrq : r ≤ q) :
    Agree E p.val q.val := by
  intro x y z hpxy hqxz
  exact (condition_partial hZF r).2 x y z
    (rel_of_le hZF hrp hpxy) (rel_of_le hZF hrq hqxz)

/-- Compatibility in the actual forcing poset is exactly graph agreement
under the explicit ground cardinal witnesses. -/
theorem agree_iff_common_extension (hZF : ZFModel E)
    {A B κ μ s : M} (hμ : E μ κ) (htwo : E (booleans hZF) κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (p q : Condition hZF A B κ) :
    Agree E p.val q.val ↔ ∃ r : Condition hZF A B κ, r ≤ p ∧ r ≤ q := by
  constructor
  · intro hagree
    obtain ⟨r, _, hrp, hrq⟩ := exists_binaryUnion_condition hZF hμ htwo hcommon hsquare p q hagree
    exact ⟨r, hrp, hrq⟩
  · rintro ⟨r, hrp, hrq⟩
    exact agree_of_common_extension hZF hrp hrq

end Boffa.InternalBinaryClosure
