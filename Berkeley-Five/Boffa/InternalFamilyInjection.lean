import Boffa.InternalFunctionFamilies

/-!
# A ground injection for an internally indexed union domain

For an actual ordinal-indexed family F of partial functions and an actual
uniform family H of injections on their domains, each input is assigned to
the pair consisting of its first occurrence index and its H-value there.
The first occurrence is obtained by Separation and internal Foundation for
a concrete first-order formula. The resulting graph is itself an actual
ground object, separated from the product of the union domain with I × β.

The family of injections and its common target β are explicit premises.
Neither external ordinal well-foundedness nor union-smallness is assumed.
This module provides the constructed injection into I × β; any further
cardinal arithmetic or smallness bound must be supplied separately.
-/

namespace Boffa.InternalFamilyInjection

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOrdinals InternalFunctionFamilies

universe u
variable {M : Type u} {E : M → M → Prop}

/-- An input occurs at an index exactly when that family value assigns it. -/
def Appears (E : M → M → Prop) (F x i : M) : Prop :=
  ∃ p : M, Rel E F i p ∧ ∃ y : M, Rel E p x y

/-- Free slots `[i,F,x]`; the bound contexts are `[p,i,F,x]` and
`[y,p,i,F,x]`. -/
def appearsFormula : Formula 3 :=
  ((relAt 2 1 0).and (relAt 1 4 0).exists_).exists_

@[simp]
theorem realize_appearsFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E appearsFormula env ↔ Appears E (env 1) (env 2) (env 0) := by
  simp only [appearsFormula, realize_exists, realize_and, realize_relAt, Appears]
  rfl

/-- A first occurrence is a member of the internal index ordinal and has
no smaller occurrence according to that same membership relation. -/
def FirstOccurrence (E : M → M → Prop) (I F x i : M) : Prop :=
  E i I ∧ Appears E F x i ∧
    ∀ j : M, E j I → Appears E F x j → ¬ E j i

/-- Free slots `[i,I,F,x]`, using the proved formula for a minimum. -/
def firstOccurrenceFormula : Formula 4 := minimumFormula appearsFormula

@[simp]
theorem realize_firstOccurrenceFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E firstOccurrenceFormula env ↔
      FirstOccurrence E (env 1) (env 2) (env 3) (env 0) := by
  simp only [firstOccurrenceFormula, minimumFormula, realize_and, realize_rename,
    Realize, realize_appearsFormula, realize_neg, FirstOccurrence]
  rfl

def firstOccurrenceVars {n : ℕ} (i I F x : Fin n) : Fin 4 → Fin n :=
  Fin.cases i (Fin.cases I (Fin.cases F (fun _ => x)))

def firstOccurrenceAt {n : ℕ} (i I F x : Fin n) : Formula n :=
  firstOccurrenceFormula.rename (firstOccurrenceVars i I F x)

@[simp]
theorem realize_firstOccurrenceAt (E : M → M → Prop) {n : ℕ}
    (i I F x : Fin n) (env : Fin n → M) :
    Realize E (firstOccurrenceAt i I F x) env ↔
      FirstOccurrence E (env I) (env F) (env x) (env i) := by
  exact (realize_rename E firstOccurrenceFormula (firstOccurrenceVars i I F x) env).trans
    (realize_firstOccurrenceFormula E (fun j => env (firstOccurrenceVars i I F x j)))

/-- This minimum principle is applied only to the displayed concrete
first-order occurrence formula, through actual internal Separation. -/
theorem exists_firstOccurrence (hZF : ZFModel E) {I F x : M}
    (hI : IsOrdinal E I) (hne : ∃ i : M, E i I ∧ Appears E F x i) :
    ∃! i : M, FirstOccurrence E I F x i := by
  have hne' : ∃ i : M, E i I ∧ Realize E appearsFormula (extend i (params2 F x)) := by
    obtain ⟨i, hi, ha⟩ := hne
    exact ⟨i, hi, (realize_appearsFormula E _).mpr ha⟩
  obtain ⟨i, hi, huniq⟩ := definable_min hZF I hI appearsFormula (params2 F x) hne'
  refine ⟨i, ?_, ?_⟩
  · refine ⟨hi.1, (realize_appearsFormula E _).mp hi.2.1, ?_⟩
    intro j hj hjappears
    exact hi.2.2 j hj ((realize_appearsFormula E _).mpr hjappears)
  · intro j hj
    exact huniq j ⟨hj.1, (realize_appearsFormula E _).mpr hj.2.1,
      fun k hk hkappears => hj.2.2 k hk ((realize_appearsFormula E _).mp hkappears)⟩

theorem firstOccurrence_unique {I F x i j : M} (hI : IsOrdinal E I)
    (hi : FirstOccurrence E I F x i) (hj : FirstOccurrence E I F x j) : i = j := by
  rcases hI.2.2 i hi.1 j hj.1 with hij | hij | hji
  · exact False.elim (hj.2.2 i hi.1 hi.2.1 hij)
  · exact hij
  · exact False.elim (hi.2.2 j hj.1 hj.2.1 hji)

theorem firstOccurrence_of_mem_domain (hZF : ZFModel E) {F I A B x : M}
    (hI : IsOrdinal E I)
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hx : E x (domain hZF (familyUnion hZF F A B) A)) :
    ∃! i : M, FirstOccurrence E I F x i :=
  exists_firstOccurrence hZF hI ((mem_familyUnion_domain hZF hF x).mp hx)

/-- The intended graph value is the ordered pair of the least occurrence
index and the value of that index's actual injector graph. -/
def InjectionDescription (E : M → M → Prop) (I F H x z : M) : Prop :=
  ∃ i : M, FirstOccurrence E I F x i ∧
    ∃ e : M, Rel E H i e ∧
      ∃ b : M, Rel E e x b ∧ IsOrderedPair E z i b

/-- Free slots `[x,z,F,H,I]`. The three bound contexts are
`[i,x,z,F,H,I]`, `[e,i,x,z,F,H,I]`, and `[b,e,i,x,z,F,H,I]`. -/
def injectionDescriptionFormula : Formula 5 :=
  ((firstOccurrenceAt 0 5 3 1).and
    ((relAt 5 1 0).and
      ((relAt 1 3 0).and (orderedPairAt 4 2 0)).exists_).exists_).exists_

@[simp]
theorem realize_injectionDescriptionFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E injectionDescriptionFormula env ↔
      InjectionDescription E (env 4) (env 2) (env 3) (env 0) (env 1) := by
  simp only [injectionDescriptionFormula, realize_exists, realize_and,
    realize_firstOccurrenceAt, realize_relAt, realize_orderedPairAt, InjectionDescription]
  rfl

def injectionParameters (F H I : M) : Fin 3 → M :=
  extend F (extend H (extend I Fin.elim0))

/-- The chosen graph is an actual ground set constructed by formula
Separation in the actual Cartesian product of its stated bounds. -/
noncomputable def familyInjection (hZF : ZFModel E) (F H I A B β : M) : M :=
  graph hZF injectionDescriptionFormula (injectionParameters F H I)
    (domain hZF (familyUnion hZF F A B) A) (product hZF I β)

theorem rel_familyInjection (hZF : ZFModel E) (F H I A B β x z : M) :
    Rel E (familyInjection hZF F H I A B β) x z ↔
      E x (domain hZF (familyUnion hZF F A B) A) ∧
      E z (product hZF I β) ∧ InjectionDescription E I F H x z := by
  rw [familyInjection, rel_graph]
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    realize_injectionDescriptionFormula E _))

theorem familyInjection_relation (hZF : ZFModel E) (F H I A B β : M) :
    IsRelation E (familyInjection hZF F H I A B β)
      (domain hZF (familyUnion hZF F A B) A) (product hZF I β) :=
  graph_relation hZF injectionDescriptionFormula (injectionParameters F H I) _ _

theorem injectionDescription_functional (hZF : ZFModel E) {F H I A β x z w : M}
    (hI : IsOrdinal E I)
    (hH : IsFunction E H I (allPartialFunctions hZF A β))
    (hz : InjectionDescription E I F H x z)
    (hw : InjectionDescription E I F H x w) : z = w := by
  obtain ⟨i, hi, e, hie, b, hxb, hzb⟩ := hz
  obtain ⟨j, hj, f, hjf, c, hxc, hwc⟩ := hw
  have hij := firstOccurrence_unique hI hi hj
  subst j
  have hef := hH.1.2 i e f hie hjf
  subst f
  have hbc := (value_partialFunction hZF hH hie).2 x b c hxb hxc
  subst c
  exact ((isOrderedPair_iff hZF z i b).mp hzb).trans
    ((isOrderedPair_iff hZF w i b).mp hwc).symm

theorem injectionDescription_total (hZF : ZFModel E) {F H I A B β x : M}
    (hI : IsOrdinal E I)
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hH : IsFunction E H I (allPartialFunctions hZF A β))
    (hInject : ∀ i p e : M, E i I → Rel E F i p → Rel E H i e →
      IsInjection E e (domain hZF p A) β)
    (hx : E x (domain hZF (familyUnion hZF F A B) A)) :
    ∃ z : M, E z (product hZF I β) ∧ InjectionDescription E I F H x z := by
  obtain ⟨i, hi, _⟩ := firstOccurrence_of_mem_domain hZF hI hF hx
  obtain ⟨p, hip, y, hpxy⟩ := hi.2.1
  obtain ⟨e, hie⟩ := hH.2 i hi.1
  have he := hInject i p e hi.1 hip hie
  have hxdom : E x (domain hZF p A) :=
    (isDomain_domain hZF (value_partialFunction hZF hF hip).1 x).mpr ⟨y, hpxy⟩
  obtain ⟨b, hxb⟩ := he.1.2 x hxdom
  have hb := (rel_typed hZF he.1.1.1 hxb).2
  refine ⟨orderedPair hZF i b, (mem_product hZF _ I β).mpr ⟨i, hi.1, b, hb, rfl⟩, ?_⟩
  exact ⟨i, hi, e, hie, b, hxb, (isOrderedPair_iff hZF _ i b).mpr rfl⟩

theorem injectionDescription_injective (hZF : ZFModel E) {F H I A β x y z : M}
    (hH : IsFunction E H I (allPartialFunctions hZF A β))
    (hInject : ∀ i p e : M, E i I → Rel E F i p → Rel E H i e →
      IsInjection E e (domain hZF p A) β)
    (hx : InjectionDescription E I F H x z)
    (hy : InjectionDescription E I F H y z) : x = y := by
  obtain ⟨i, hi, e, hie, b, hxb, hzib⟩ := hx
  obtain ⟨j, _, f, hjf, c, hyc, hzjc⟩ := hy
  have hpairs : orderedPair hZF i b = orderedPair hZF j c :=
    ((isOrderedPair_iff hZF z i b).mp hzib).symm.trans
      ((isOrderedPair_iff hZF z j c).mp hzjc)
  obtain ⟨hij, hbc⟩ := (orderedPair_eq_iff hZF i b j c).mp hpairs
  subst j
  subst c
  have hef := hH.1.2 i e f hie hjf
  subst f
  obtain ⟨p, hip, _⟩ := hi.2.1
  exact (hInject i p e hi.1 hip hie).2 x y b hxb hyc

/-- The least-occurrence graph is an actual ground injection of the union
domain into the internal product I × β. -/
theorem familyInjection_injection (hZF : ZFModel E) {F H I A B β : M}
    (hI : IsOrdinal E I)
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hH : IsFunction E H I (allPartialFunctions hZF A β))
    (hInject : ∀ i p e : M, E i I → Rel E F i p → Rel E H i e →
      IsInjection E e (domain hZF p A) β) :
    IsInjection E (familyInjection hZF F H I A B β)
      (domain hZF (familyUnion hZF F A B) A) (product hZF I β) := by
  refine ⟨⟨⟨familyInjection_relation hZF F H I A B β, ?_⟩, ?_⟩, ?_⟩
  · intro x z w hxz hxw
    exact injectionDescription_functional hZF hI hH
      ((rel_familyInjection hZF F H I A B β x z).mp hxz).2.2
      ((rel_familyInjection hZF F H I A B β x w).mp hxw).2.2
  · intro x hx
    obtain ⟨z, hz, hdesc⟩ := injectionDescription_total hZF hI hF hH hInject hx
    exact ⟨z, (rel_familyInjection hZF F H I A B β x z).mpr ⟨hx, hz, hdesc⟩⟩
  · intro x y z hxz hyz
    exact injectionDescription_injective hZF hH hInject
      ((rel_familyInjection hZF F H I A B β x z).mp hxz).2.2
      ((rel_familyInjection hZF F H I A B β y z).mp hyz).2.2

theorem exists_familyUnion_domain_injection (hZF : ZFModel E) {F H I A B β : M}
    (hI : IsOrdinal E I)
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hH : IsFunction E H I (allPartialFunctions hZF A β))
    (hInject : ∀ i p e : M, E i I → Rel E F i p → Rel E H i e →
      IsInjection E e (domain hZF p A) β) :
    ∃ e : M, IsInjection E e
      (domain hZF (familyUnion hZF F A B) A) (product hZF I β) :=
  ⟨familyInjection hZF F H I A B β, familyInjection_injection hZF hI hF hH hInject⟩

end Boffa.InternalFamilyInjection
