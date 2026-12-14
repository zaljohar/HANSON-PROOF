import Boffa.InternalFreshLabels

namespace Boffa.InternalFreshLabels
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalCardinals InternalBitNames InternalForcingCardinals
  InternalRankReservoir InternalOmega InternalTripleForcing InternalFamilyClosure
  InternalFreshRows InternalFiniteSequences InternalFullNameDecisions

universe u
variable {M : Type u} {E : M → M → Prop}

def middleFormula : Formula 2 := (coordinateAt 3 1 2 0).exists_.exists_

theorem middle_spec (hZF : ZFModel E) (i c : M) :
    Realize E middleFormula (extend i (extend c Fin.elim0)) ↔
      ∃ x ξ, c = triple hZF x i ξ := by
  simp only [middleFormula,realize_exists,realize_coordinateAt,isCoordinate_iff hZF]
  rfl

def keyFormula : Formula 3 :=
  ((relAt 4 3 0).and (orderedPairAt 0 1 2)).exists_.exists_

theorem key_spec (hZF : ZFModel E) (b i a : M) :
    Realize E keyFormula (extend i (extend a (extend b Fin.elim0))) ↔
      ∃ x, Rel E b a (orderedPair hZF x i) := by
  simp only [keyFormula,realize_exists,realize_and,realize_relAt,realize_orderedPairAt,
    isOrderedPair_iff hZF]
  change (∃ x k, Rel E b a k ∧ k = orderedPair hZF x i) ↔ _
  constructor
  · rintro ⟨x,k,h,rfl⟩
    exact ⟨x,h⟩
  · rintro ⟨x,h⟩
    exact ⟨x,_,h,rfl⟩

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
local notation "K" => kappa hZF hAC
local notation "Coords" => coordinates hZF I K

/-- One small set covers all second coordinates of the condition and the
protected tuple. A single injection provides fresh partners for all fibers. -/
theorem fresh_labels (p : Condition hZF hAC I) {b : M}
    (hb : IsFiniteSequence E b (product hZF I K)) :
    ∃ S T H, Subset E S K ∧ (∀ x, E x T ↔ E x K ∧ ¬ E x S) ∧
      IsInjection E H S T ∧
      (∀ x i ξ d, Rel E p.val (triple hZF x i ξ) d → E i S) ∧
      (∀ a x i, Rel E b a (orderedPair hZF x i) → E i S) := by
  obtain ⟨s,e,hw⟩ := exists_exact_witnesses hZF hAC
  have common := witnesses_common_bound hZF hw
  have hp := (InternalManuscriptDecisions.condition_iff hZF hAC I p.val).mp p.property
  have hd := isDomain_domain hZF hp.1.1
  have hin : Injects E (domain hZF p.val Coords) (mu hZF hAC) :=
    condition_domain_injects_common hZF (A := Coords) (B := booleans hZF) p.property common
  obtain ⟨D,hD,ds⟩ := project hZF hAC hin K middleFormula Fin.elim0 (by
    intro c i j _ hi hj
    obtain ⟨x,u,hx⟩ := (middle_spec hZF i c).mp hi
    obtain ⟨y,v,hy⟩ := (middle_spec hZF j c).mp hj
    exact ((triple_eq_iff hZF x i u y j v).mp (hx.symm.trans hy)).2.1)
  obtain ⟨n,hn,hfn⟩ := (finiteSequence_iff hZF _ _).mp hb
  have hnK := hw.1.2.1.1.1 _ hw.1.2.2.1 n (hw.2.1 n hn)
  obtain ⟨B,hB,bs⟩ := project hZF hAC (common n hnK) K keyFormula (extend b Fin.elim0) (by
    intro a i j _ hi hj
    obtain ⟨x,hx⟩ := (key_spec hZF b i a).mp hi
    obtain ⟨y,hy⟩ := (key_spec hZF b j a).mp hj
    exact ((orderedPair_eq_iff hZF x i y j).mp (hfn.1.2 a _ _ hx hy)).2)
  have hs := union_bound hZF hAC hD hB hw.2.1 ⟨s,hw.2.2.1⟩
  obtain ⟨T,H,ht,hi⟩ := fresh_injection hZF hAC hw hs
  refine ⟨_,T,H,?_,ht,hi,?_,?_⟩
  · intro i h
    exact ((mem_binaryUnion hZF i D B).mp h).elim
      (fun hd => ((ds i).mp hd).1) (fun hb => ((bs i).mp hb).1)
  · intro x i ξ d h
    have hmem := (rel_typed hZF hp.1.1 h).1
    obtain ⟨y,_,j,hj,v,_,he⟩ := (mem_coordinates hZF _ I K).mp hmem
    have eq := ((triple_eq_iff hZF _ _ _ _ _ _).mp he).2.1
    exact (mem_binaryUnion hZF _ _ _).mpr (Or.inl ((ds i).mpr
      ⟨eq.symm ▸ hj,_,(hd _).mpr ⟨d,h⟩,(middle_spec hZF _ _).mpr ⟨x,ξ,rfl⟩⟩))
  · intro a x i h
    obtain ⟨ha,hk⟩ := rel_typed hZF hfn.1.1 h
    obtain ⟨y,_,j,hj,he⟩ := (mem_product hZF _ I K).mp hk
    have eq := ((orderedPair_eq_iff hZF x i y j).mp he).2
    exact (mem_binaryUnion hZF _ _ _).mpr (Or.inr ((bs i).mpr
      ⟨eq.symm ▸ hj,a,ha,(key_spec hZF _ _ _).mpr ⟨x,h⟩⟩))

end Boffa.InternalFreshLabels
