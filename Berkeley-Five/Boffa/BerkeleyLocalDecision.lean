import Boffa.BerkeleySupport
import Boffa.BerkeleyThreeDecision

/-!
# Internal decisions for projected tests

In an arbitrary model of ZF the projection can have a different order
component below each starting condition. Given the internal trees and
a formula for the projected test on that component, Separation constructs
the complete family of Boolean values. The projection law proves their
regularity. The thinning theorem then gives simultaneous decisions.
-/

namespace Berkeley.Support

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalFiniteSequences InternalOmega InternalFreeUltrafilter InternalRelationOperations
  InternalUltrafilterTrees InternalTreePureDecision GroundNameMap ForcingSemantics

universe u v w t
variable {M : Type u} {E : M → M → Prop} {P : Type v} {Q : Type w}
  [Preorder P] [Preorder Q] {Name : Type t}

/-- The first three variables in the body are the tested condition,
the point of the ground domain, and the candidate Boolean value.
A fourth slot holds the whole condition set. -/
private def traceVars (n : ℕ) : Fin (n+2) → Fin (n+4) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ))

private def traceFormula {n : ℕ} (φ : Formula (n+2)) : Formula (n+3) :=
  .all (.iff (.member 0 2) (.and (.member 0 3) (φ.rename (traceVars n))))

private theorem trace_spec {n : ℕ} (φ : Formula (n+2)) (params : Fin n → M)
    (a x r : M) :
    Realize E (traceFormula φ) (extend x (extend r (extend a params))) ↔
      ∀ p, E p r ↔ E p a ∧ Realize E φ (extend p (extend x params)) := by
  have h (p : M) :
      (fun i => extend p (extend x (extend r (extend a params))) (traceVars n i)) =
      extend p (extend x params) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  simp only [traceFormula,Realize,realize_iff,realize_and,realize_rename,h]
  rfl

/-- All the traces are collected by one function in the ground model. -/
theorem coded_traces (hz : ZFModel E) {n : ℕ} (φ : Formula (n+2))
    (params : Fin n → M) (a D : M) :
    ∃ f, IsFunction E f D (power hz a) ∧
      ∀ x r, Rel E f x r → ∀ p,
        E p r ↔ E p a ∧ Realize E φ (extend p (extend x params)) := by
  let η := extend a params
  refine ⟨graph hz (traceFormula φ) η D (power hz a),?_,?_⟩
  · apply graph_function
    · intro x y z _ _ _ hxy hxz
      apply hz.extensionality
      intro p
      exact ((trace_spec φ params a x y).mp hxy p).trans
        ((trace_spec φ params a x z).mp hxz p).symm
    · intro x _
      obtain ⟨y,hy⟩ := hz.separation (n+1) φ (extend x params) a
      exact ⟨y,(mem_power hz y a).mpr (fun p h => ((hy p).mp h).1),
        (trace_spec φ params a x y).mpr hy⟩
  · intro x r h
    exact (trace_spec φ params a x r).mp ((rel_graph hz _ _ _ _ x r).mp h).2.2

variable {D : M}

/-- A component of the projection represented by ground trees. The
predicate on the colors yields the three-valued bound in §5.
The only formula required is the projected membership test. -/
structure TreePresentation (hz : ZFModel E) (test : Q → Domain E D → Prop)
    (q : Q) where
  w : M
  U : M
  proper : Proper E w (fun a => E a U)
  complete : ∀ g, IsFunction E g (omega hz) U →
    ∃ a, E a U ∧ ∀ i b, Rel E g i b → Subset E a b
  homogeneous : ∀ g, IsFunction E g w (power hz D) →
    ∃ c a, E c (power hz D) ∧ E a U ∧ ∀ x, E x a → Rel E g x c
  atTree : M → M → Q
  start : ∃ t T, IsTree E w U (finiteSequences hz w) t T ∧ atTree t T ≤ q
  mono : ∀ t T s R, IsTree E w U (finiteSequences hz w) t T →
    IsTree E w U (finiteSequences hz w) s R →
    Stronger E s R t T → atTree s R ≤ atTree t T
  lift : ∀ t T, IsTree E w U (finiteSequences hz w) t T →
    ∀ r, r ≤ atTree t T → ∃ s R, IsTree E w U (finiteSequences hz w) s R ∧
      Stronger E s R t T ∧ atTree s R ≤ r
  n : ℕ
  formula : Formula (n+2)
  params : Fin n → M
  defines : ∀ t T, IsTree E w U (finiteSequences hz w) t T →
    ∀ x : Domain E D, test (atTree t T) x ↔
      Realize E formula (extend (orderedPair hz t T) (extend x.val params))

def Presented (hz : ZFModel E) (test : Q → Domain E D → Prop) : Prop :=
  ∀ q, Nonempty (TreePresentation hz test q)

variable (hz : ZFModel E) (π : Projection P Q) (F : AtomicForcing P Name)
  (τ : Domain E D → Name) (z : Name)

theorem regular_family {q : Q} (c : TreePresentation hz (π.test F τ z) q) :
    ∃ B f, IsFunction E f D B ∧
      (∀ d r, E d D → Rel E f d r →
        RegularCode hz c.w c.U (finiteSequences hz c.w) r) ∧
      ∀ (x : Domain E D) r, Rel E f x.val r → ∀ a A,
        IsTree E c.w c.U (finiteSequences hz c.w) a A →
        (π.test F τ z (c.atTree a A) x ↔ E (orderedPair hz a A) r) := by
  obtain ⟨a,ha⟩ := exists_treeCarrier hz c.w c.U (finiteSequences hz c.w)
  obtain ⟨f,hf,read⟩ := coded_traces hz c.formula c.params a D
  have spec (x : Domain E D) (r : M) (hr : Rel E f x.val r)
      (s R : M) (hs : IsTree E c.w c.U (finiteSequences hz c.w) s R) :
      π.test F τ z (c.atTree s R) x ↔ E (orderedPair hz s R) r := by
    have hmem := (ha (orderedPair hz s R)).mpr
      ⟨s,R,(isOrderedPair_iff hz _ _ _).mpr rfl,hs⟩
    exact (c.defines s R hs x).trans
      (((read _ _ hr _).trans (and_iff_right hmem)).symm)
  refine ⟨_,f,hf,?_,spec⟩
  intro d r hd hr
  have value := spec ⟨d,hd⟩ r hr
  constructor
  · intro t T s S hT hS hst ht
    exact (value s S hS).mp
      (π.test_mono (c.mono t T s S hT hS hst) ((value t T hT).mpr ht))
  · intro t T hT h
    apply (value t T hT).mp
    apply π.test_stable
    intro p hpt
    obtain ⟨s,S,hS,hst,hsp⟩ := c.lift t T hT p hpt
    obtain ⟨v,V,hV,hvs,hv⟩ := h s S hS hst
    exact ⟨_,(c.mono s S v V hS hV hvs).trans hsp,(value v V hV).mpr hv⟩

/-- Meet the internal dense requirement on the order component of q. -/
theorem uniform_of_presented (h : Presented hz (π.test F τ z)) :
    Uniform (π.test F τ z) := by
  intro q
  obtain ⟨c⟩ := h q
  obtain ⟨t,T,hT,ht⟩ := c.start
  obtain ⟨B,f,hf,reg,read⟩ := regular_family hz π F τ z c
  obtain ⟨R,Y,hR,hRT,hY⟩ := uniform_three hz c.proper c.complete c.homogeneous hT hf reg
  refine ⟨_,(c.mono t T t R hT hR ⟨fun _ h => h,hRT⟩).trans ht,?_⟩
  intro x
  obtain ⟨r,hr⟩ := hf.2 x.val x.property
  obtain ⟨he,hn⟩ := hY.2 _ _ x.property hr
  by_cases hy : E x.val Y
  · exact Or.inl ((read x r hr t R hR).mpr (he.mp hy))
  · refine Or.inr ?_
    intro p hp hpos
    obtain ⟨s,S,hS,hsr,hsp⟩ := c.lift t R hR p hp
    exact hn hy s S hS hsr ((read x r hr s S hS).mp (π.test_mono hsp hpos))

end Berkeley.Support
