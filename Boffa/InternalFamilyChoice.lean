import Boffa.InternalChoiceSelection

/-!
# Actual internally indexed families of domain injections

For an actual internal family of partial functions, suppose each member's
internal domain has an injection into a single specified ground bound.
Ordinary internal Choice then supplies one actual ground function selecting
these injections, indexed by the same ground set.

The selecting predicate is an explicit pure-membership formula. Its possible
outputs are bounded by the already constructed set of partial-function graphs,
so the selecting family follows from internal bounded selection. External
choice of a family of witnesses is not substituted for a ground object.

This module does not derive the common bound. It makes precisely the supplied
uniform bound effective for the later indexed-union construction.
-/

namespace Boffa.InternalFamilyChoice

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalChoiceSelection

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Slots `[i,e,F,β]`: the graph e injects the domain of the F-value at i
into β. Under the two binders the context is `[d,p,i,e,F,β]`. -/
def injectorFormula : Formula 4 :=
  ((relAt 4 2 1).and ((domainAt 0 1).and (injectionAt 3 0 5))).exists_.exists_

theorem realize_injectorFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E injectorFormula env ↔ ∃ p d : M,
      Rel E (env 2) (env 0) p ∧ IsDomain E d p ∧ IsInjection E (env 1) d (env 3) := by
  simp only [injectorFormula, realize_exists, realize_and, realize_relAt,
    realize_domainAt, realize_injectionAt]
  rfl

/-- An injection defined on the constructed domain of p is, in particular,
a partial-function graph with inputs bounded by A. Thus all candidate
injectors belong to one actual internal set. -/
theorem injection_on_domain_mem_allPartialFunctions (hZF : ZFModel E)
    {e p A β : M} (he : IsInjection E e (domain hZF p A) β) :
    E e (allPartialFunctions hZF A β) := by
  apply (mem_allPartialFunctions hZF e A β).mpr
  refine ⟨?_, he.1.1.2⟩
  intro z hz
  obtain ⟨x, hx, y, hy, hpair⟩ := he.1.1.1 z hz
  exact ⟨x, ((mem_domain hZF x p A).mp hx).1, y, hy, hpair⟩

/-- Internal Choice turns pointwise existence of uniformly bounded domain
injections into an actual internal selecting function H. In particular H is
an object of the ground membership structure, rather than an externally
indexed assignment of witnesses. -/
theorem exists_injector_family (hZF : ZFModel E) (hAC : Choice E)
    {F I A B β : M}
    (hF : IsFunction E F I (allPartialFunctions hZF A B))
    (hBounds : ∀ i p : M, E i I → Rel E F i p →
      ∃ e : M, IsInjection E e (domain hZF p A) β) :
    ∃ H : M, IsFunction E H I (allPartialFunctions hZF A β) ∧
      ∀ i p e : M, E i I → Rel E F i p → Rel E H i e →
        IsInjection E e (domain hZF p A) β := by
  have htotal : ∀ i : M, E i I → ∃ e : M,
      E e (allPartialFunctions hZF A β) ∧
      Realize E injectorFormula (extend i (extend e (params2 F β))) := by
    intro i hi
    obtain ⟨p, hip⟩ := hF.2 i hi
    obtain ⟨e, he⟩ := hBounds i p hi hip
    have hp : IsPartialFunction E p A B :=
      (mem_allPartialFunctions hZF p A B).mp (rel_typed hZF hF.1.1 hip).2
    exact ⟨e, injection_on_domain_mem_allPartialFunctions hZF he,
      (realize_injectorFormula E _).mpr
        ⟨p, domain hZF p A, hip, isDomain_domain hZF hp.1, he⟩⟩
  obtain ⟨H, hH, hselect⟩ := bounded_selection hZF hAC injectorFormula
    (params2 F β) I (allPartialFunctions hZF A β) htotal
  refine ⟨H, hH, ?_⟩
  intro i p e _ hip hie
  obtain ⟨q, d, hiq, hd, he⟩ := (realize_injectorFormula E _).mp (hselect i e hie)
  have hpq : p = q := hF.1.2 i p q hip hiq
  subst q
  have hp : IsPartialFunction E p A B :=
    (mem_allPartialFunctions hZF p A B).mp (rel_typed hZF hF.1.1 hip).2
  have hd_eq : d = domain hZF p A := domain_unique hZF hd (isDomain_domain hZF hp.1)
  exact hd_eq ▸ he

/-- The same conclusion using the explicit ZFC ground-model package. -/
theorem exists_injector_family_of_zfc (hZFC : ZFCModel E)
    {F I A B β : M}
    (hF : IsFunction E F I (allPartialFunctions hZFC.1 A B))
    (hBounds : ∀ i p : M, E i I → Rel E F i p →
      ∃ e : M, IsInjection E e (domain hZFC.1 p A) β) :
    ∃ H : M, IsFunction E H I (allPartialFunctions hZFC.1 A β) ∧
      ∀ i p e : M, E i I → Rel E F i p → Rel E H i e →
        IsInjection E e (domain hZFC.1 p A) β :=
  exists_injector_family hZFC.1 hZFC.2 hF hBounds

end Boffa.InternalFamilyChoice
