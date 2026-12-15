import Boffa.InternalWellOrdering
import Boffa.InternalWellOrders

/-!
# Transporting an internal ordinal order along an injection

An actual injection from an internal ordinal into A gives an actual relation
wellordering its actual range. The least-element proof separates the inverse
image of each supplied ground subset before using internal ordinal minima.
-/

namespace Boffa.InternalWellOrderTransport

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOrdinals InternalWellOrders InternalWellOrdering

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Slots `[x,y,e]`: some ordered source indices map to x and y. -/
def transportFormula : Formula 3 :=
  ((relAt 4 1 2).and ((relAt 4 0 3).and (Formula.member 1 0))).exists_.exists_

@[simp]
theorem realize_transportFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E transportFormula env ↔
      ∃ i j : M, Rel E (env 2) i (env 0) ∧
        Rel E (env 2) j (env 1) ∧ E i j := by
  simp only [transportFormula, realize_exists, realize_and, realize_relAt, Realize]
  rfl

noncomputable def transport (hZF : ZFModel E) (e A : M) : M :=
  graph hZF transportFormula (fun _ : Fin 1 => e) (range hZF e A) (range hZF e A)

theorem transport_relation (hZF : ZFModel E) (e A : M) :
    IsRelation E (transport hZF e A) (range hZF e A) (range hZF e A) :=
  graph_relation hZF transportFormula (fun _ : Fin 1 => e) _ _

theorem rel_transport (hZF : ZFModel E) {e H A : M}
    (he : IsRelation E e H A) (x y : M) :
    Rel E (transport hZF e A) x y ↔
      ∃ i j : M, Rel E e i x ∧ Rel E e j y ∧ E i j := by
  rw [transport, rel_graph, realize_transportFormula]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨i, j, hix, hjy, hij⟩
    exact ⟨rel_mem_range hZF he hix, rel_mem_range hZF he hjy, i, j, hix, hjy, hij⟩

/-- Slots `[i,e,S]`: the represented image of i belongs to S. -/
def imageInFormula : Formula 3 :=
  ((relAt 2 1 0).and (Formula.member 0 3)).exists_

@[simp]
theorem realize_imageInFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E imageInFormula env ↔ ∃ x : M, Rel E (env 1) (env 0) x ∧ E x (env 2) := by
  simp only [imageInFormula, realize_exists, realize_and, realize_relAt, Realize]
  rfl

theorem transport_wellOrder (hZF : ZFModel E) {e H A : M}
    (hH : IsOrdinal E H) (he : IsInjection E e H A) :
    IsWellOrder E (transport hZF e A) (range hZF e A) := by
  have hrel := he.1.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ hxx
    obtain ⟨i, j, hix, hjx, hij⟩ := (rel_transport hZF hrel x x).mp hxx
    have hij' := he.2 i j x hix hjx
    exact not_mem_self hZF j (hij' ▸ hij)
  · intro x y z _ _ _ hxy hyz
    obtain ⟨i, j, hix, hjy, hij⟩ := (rel_transport hZF hrel x y).mp hxy
    obtain ⟨k, l, hky, hlz, hkl⟩ := (rel_transport hZF hrel y z).mp hyz
    have hjk := he.2 j k y hjy hky
    subst k
    have hlH := (rel_typed hZF hrel hlz).1
    exact (rel_transport hZF hrel x z).mpr
      ⟨i, l, hix, hlz, hH.2.1 l hlH j hkl i hij⟩
  · intro x y hx hy
    obtain ⟨i, hi, hix⟩ := (mem_range_typed hZF hrel x).mp hx
    obtain ⟨j, hj, hjy⟩ := (mem_range_typed hZF hrel y).mp hy
    rcases hH.2.2 i hi j hj with hij | hij | hji
    · exact Or.inl ((rel_transport hZF hrel x y).mpr ⟨i, j, hix, hjy, hij⟩)
    · subst j
      exact Or.inr (Or.inl (he.1.1.2 i x y hix hjy))
    · exact Or.inr (Or.inr ((rel_transport hZF hrel y x).mpr ⟨j, i, hjy, hix, hji⟩))
  · intro S hS hne
    have hnonempty : ∃ i : M, E i H ∧
        Realize E imageInFormula (extend i (params2 e S)) := by
      obtain ⟨x, hxS⟩ := hne
      obtain ⟨i, hi, hix⟩ := (mem_range_typed hZF hrel x).mp (hS x hxS)
      exact ⟨i, hi, (realize_imageInFormula E _).mpr ⟨x, hix, hxS⟩⟩
    obtain ⟨i, hi, _⟩ := definable_min hZF H hH imageInFormula (params2 e S) hnonempty
    obtain ⟨x, hix, hxS⟩ := (realize_imageInFormula E _).mp hi.2.1
    refine ⟨x, hxS, ?_⟩
    intro y hyS hyx
    obtain ⟨j, k, hjy, hkx, hjk⟩ := (rel_transport hZF hrel y x).mp hyx
    have hki := he.2 k i x hkx hix
    subst k
    exact hi.2.2 j (rel_typed hZF hrel hjy).1
      ((realize_imageInFormula E _).mpr ⟨y, hjy, hyS⟩) hjk

theorem injection_bijection_to_range (hZF : ZFModel E) {e H A : M}
    (he : IsInjection E e H A) : IsBijection E e H (range hZF e A) := by
  refine ⟨injection_to_range hZF he, ?_⟩
  intro y hy
  exact ((mem_range hZF y e A).mp hy).2

/-- The inverse of the original injection is an actual order isomorphism
from the transported wellorder to its source ordinal. -/
theorem transport_isomorphism (hZF : ZFModel E) {e H A : M}
    (he : IsInjection E e H A) :
    ∃ f : M, IsBijection E f (range hZF e A) H ∧
      ∀ x y i j : M, Rel E f x i → Rel E f y j →
        (Rel E (transport hZF e A) x y ↔ E i j) := by
  let D := range hZF e A
  let f := inverse hZF e H D
  have heb := injection_bijection_to_range hZF he
  have her := heb.1.1.1.1
  refine ⟨f, inverse_bijection hZF heb, ?_⟩
  intro x y i j hxi hyj
  have hix : Rel E e i x := (rel_inverse hZF her x i).mp hxi
  have hjy : Rel E e j y := (rel_inverse hZF her y j).mp hyj
  constructor
  · intro hxy
    obtain ⟨i', j', hi'x, hj'y, hi'j'⟩ := (rel_transport hZF he.1.1.1 x y).mp hxy
    have hi'i := he.2 i' i x hi'x hix
    have hj'j := he.2 j' j y hj'y hjy
    exact hi'i ▸ hj'j ▸ hi'j'
  · intro hij
    exact (rel_transport hZF he.1.1.1 x y).mpr ⟨i, j, hix, hjy, hij⟩

end Boffa.InternalWellOrderTransport
