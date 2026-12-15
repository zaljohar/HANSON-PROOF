import Boffa.BerkeleyRoute
import Boffa.BerkeleyWGraph
import Boffa.BerkeleyWCode
import Boffa.BerkeleyWMarginal
import Boffa.BerkeleyWNames
import Boffa.BerkeleyWNamesForcing
import Boffa.BerkeleyWOverlap
import Boffa.BerkeleyWGroupPresentation
import Boffa.BerkeleyWForce

/-!
# From the two Berkeley cardinals to the power-set shift

The forcing diagram, its coordinate action, and the names below are all
constructed over one membership structure. The same generic is used for
every instance of the pullback argument and for both coding directions.
-/
namespace Berkeley
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalCumulativeHierarchy InternalGraphNeighborhoods InternalVertexStage
  GroundPoset GroundNameMap Symmetric WForce WMarginal WGroup BoffaTheory

section
variable {M : Type} {E : M → M → Prop} {hz : ZFModel E}
  {I κ D : M} {d : Diagram hz}

theorem windows (o : Orders hz (product hz I (omega hz)) d)
    (v : Properties hz κ d) (R T : M) (hD : Subset E (omega hz) D)
    (good : ∀ a, E a d.O → Tensor.Good hz D (d.K a) (d.U a))
    (G : Set (Condition d.poset)) (hG : Generic d.poset G) :
    WNames.Windows ((presentation o v R T).system G hG) D I R T := by
  let m := (presentation o v R T).system G hG
  intro b hs hi
  have hb := d.supported o hs hi
  let π := d.projection hb
  refine ⟨d.Local b,π,?_,?_⟩
  · intro A hA τ hτ z move
    refine d.presented hb (fun a ha => Tensor.complete hz (good a ha) hD)
      (fun a ha => (good a ha).smaller hA) _ ?_
    intro a _ _
    exact WTest.from_positives m π (fun q => q.val) (d.projGraph b)
      (d.projGraph_iff hb) z (fun _ _ e => Subtype.ext e) d.projGraph_self hτ move a
  · intro g hg hf p r hp hr le
    obtain ⟨C,hC,hfix,disjoint⟩ := WGroup.separate o v hb hs hg hf p r hp hr
    obtain ⟨F,hF,l,move⟩ := WGroup.lift o v G hG hC
    obtain ⟨hq,eq,overlap⟩ := disjoint (F.condition p) (move p)
    obtain ⟨t,ht,htr⟩ := d.amalgamate o v hb _ r hq hr overlap
      ⟨π.project r,le.trans (le_of_eq eq),le_rfl⟩
    exact ⟨F,hF,C,l,hfix,t,htr,ht⟩

end

/-- The statement is the original construction obligation, with no inputs
beyond those supplied by Section 2 and the finite block theorem. -/
theorem construction : Construction := by
  intro W _ E hz δ Δ S θ ξ D C κ U _ hδ hω _ hs ht _ _ hθ hd hC _ _ hu _
  obtain ⟨I,L,f,H⟩ := WGraph.construct hz hδ hω hs ht hd
  obtain ⟨X,hX⟩ := H.family
  let R := edgeGraph hz I
  let T := colorGraph hz I L
  obtain ⟨d,o,v,good⟩ := WMarginal.exists_diagram hz (product hz I (omega hz)) hC hu
  have hD : Subset E (omega hz) D := fun n hn =>
    isLevel_contains_index hz hd n (hd.1.1 _ hθ n hn)
  let p := presentation o v R T
  refine ⟨p,?_⟩
  intro G hG
  let ac := WGroup.action o v R T G hG
  let τ := WNames.copies (p.system G hG) ac (WNames.rows o v)
  exact WNames.realize (p.system G hG) ac H.nonempty (windows o v R T hD good G hG) τ hX

/-- The main theorem, with just the relative consistency hypothesis. -/
theorem countableShift (h : ConTwo) : CountableShift := manuscript construction h

/-- The expanded conclusion displays the external membership automorphism
and the two Scott predicates, including the internal power set. -/
theorem main (h : RelationalLogic.Consistent theoryTwo) :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E),
      ZFModel E ∧ ∃ x c p, ScottCardinals.Scott E x c ∧ IsPowerset E x p ∧
        ScottCardinals.Scott E p (j.toEquiv c) :=
  countableShift h

theorem consistency (h : ConTwo) : ConBoffa := conBoffa_iff.mpr (countableShift h)

end Berkeley
