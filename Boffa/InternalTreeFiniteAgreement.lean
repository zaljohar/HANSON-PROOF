import Boffa.InternalTreeBranchTail
import Boffa.ManuscriptGraphShift

namespace Boffa.InternalTreeBranch

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalFiniteSequences InternalFreeUltrafilter
  InternalUltrafilterTrees InternalTreeNameForcing InternalTreePureDecision
  InternalTreePrefix InternalTreeTailCones InternalSetNames InternalCheckNames
  InternalGroundCones InternalConeNameTransport InternalChoice InternalOmegaSquared
  GroundPoset GenericQuotient ForcingSemantics SequenceCompactness

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E) (hc : Choice E) {U : M} (hU : Free E (omega hz) U)

local notation "w" => omega hz
local notation "P" => InternalTreeNameForcing.forcing hz U
local notation "topP" => InternalTreeNameForcing.top hz U hU
local notation "ord" => orderGraph hz U
local notation "hord" => order_spec hz U
local notation "F" => InternalTreeNameForcing.atomic hz U

include hc hU in
/-- One empty-stem tree decides all members of a standard finite list. -/
theorem decide_finite (b : Name E (P).carrier) (φ : ℕ → Formula 1) (n : ℕ) :
    ∃ T, ∃ hT : IsTree E w U (nodes hz w) (empty hz) T,
      ∀ k < n, Decision F (φ k) (fun _ => b) (ofTree hz U hT) := by
  induction n with
  | zero => exact ⟨_,full_tree hz hU,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨T,hT,hdec⟩ := ih
    obtain ⟨R,hR,hRT,hnew⟩ := pure_forces hz U hc hU (φ n) (fun _ => b) hT
    have hle := (le_ofTree hz U hT hR).mpr ⟨fun _ h => h,hRT⟩
    refine ⟨R,hR,fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · exact decision_mono F (φ k) (fun _ => b) hle (hdec k h)
    · exact hnew

include hz hc hU in
/-- Manuscript Lemma 1, starting with a countable ground model of ZFC.
Finite agreement is witnessed inside a single full tree-generic extension. -/
theorem finite_agreement [Countable M] : FiniteAgreement.{u} tailPair := by
  intro φ n
  obtain ⟨b,hb⟩ := exists_branchName hz hU
  obtain ⟨T,hT,hdec⟩ := decide_finite hz hc hU b φ n
  obtain ⟨a,t,R,Q,ha,hct,hR,hQt,hRT,hQT,hRQ⟩ := exists_shift_trees hz hU hT
  obtain ⟨C,D,f,hC,hD,hiso,hf⟩ := exists_tail_cone_iso hz U ha hR hct hQt hRQ
  let p := ofTree hz U hR
  let q := ofTree hz U hQt
  have hpq : Rel E f p.val q.val := (hf _ _).mpr
    ⟨(hC _).mpr ⟨p.property,(hord p p).mpr le_rfl⟩,
      (hD _).mpr ⟨q.property,(hord q q).mpr le_rfl⟩,
      empty hz,R,t,Q,(isOrderedPair_iff hz _ _ _).mpr rfl,
      (isOrderedPair_iff hz _ _ _).mpr rfl,hct,hRQ⟩
  have hpT : p ≤ ofTree hz U hT := (le_ofTree hz U hT hR).mpr ⟨fun _ h => h,hRT⟩
  have hqT : q ≤ ofTree hz U hT := (le_ofTree hz U hT hQt).mpr
    ⟨fun x h => (mem_empty hz x h).elim,hQT⟩
  have laws := OrderLaws.of_poset hord
  have src := DownClosed.of_cone laws p.property hC
  have dst := DownClosed.of_cone laws q.property hD
  obtain ⟨g,hg,hinv⟩ := exists_inverse hz hiso
  obtain ⟨A,hA⟩ := exists_spread hz (P).carrier ord f
  obtain ⟨B,hB⟩ := exists_spread hz (P).carrier ord g
  have data : TransportData E (P).carrier ord C D f g A B :=
    ⟨src,dst,hiso,hg,hinv,hA,hB⟩
  obtain ⟨G,hG,hqG⟩ := GroundPoset.exists_generic P q
  let EQ := relation F G hG.filter
  let cl := nameClass F G hG.filter
  let hzG := InternalSetNameZF.zfModel hz P ord hord topP (le_top hz U hU) G hG
  have hcG := (zfcModel hz U hc hU G hG).2
  obtain ⟨hbranch,hinc⟩ := generic_branch_increasing hz hU G hG hb
  obtain ⟨htail,hshift⟩ := mapped_branch_tail hz hU G hG hqG hD src hiso hA
    (fun p' q' hp' => ((hf p' q').mp hp').2.2) hb
  let c := mapName hz A b
  let v := params2 (cl b) (cl c)
  refine ⟨Carrier F G hG.filter,EQ,v,hzG,hcG,(tail_spec EQ v).mpr ?_,?_⟩
  · exact ⟨omega hzG,(omegaSet_iff_eq hzG _).mpr rfl,hbranch,htail,hinc,
      fun i hi j hj y => ((isSuccessor_iff hzG j i).mp hj).symm ▸ hshift i hi y⟩
  · intro k hk
    have realized (ψ : Formula 1) (a' : Name E (P).carrier)
        (hf' : Forces F q ψ (fun _ => a')) : Realize EQ ψ (fun _ => cl a') :=
      (GroundForcing.truth hz (InternalSetNameRepresentation.representation hz P ord hord)
        G hG ψ (fun _ => a')).mpr ⟨q,hqG,hf'⟩
    have transfer (ψ : Formula 1) (h : Forces F (ofTree hz U hT) ψ (fun _ => b)) :
        Realize EQ ψ (fun _ => cl b) ∧ Realize EQ ψ (fun _ => cl c) :=
      ⟨realized ψ b (forces_mono F hqT ψ _ h),realized ψ c
        ((forces_transport hz P hord data ψ p q hpq (fun _ => b)).mp
          (forces_mono F hpT ψ _ h))⟩
    rcases hdec k hk with h | h
    · exact iff_of_true (transfer (φ k) h).1 (transfer (φ k) h).2
    · exact iff_of_false ((realize_neg (φ k) _).mp (transfer (φ k).neg h).1)
        ((realize_neg (φ k) _).mp (transfer (φ k).neg h).2)

end Boffa.InternalTreeBranch

namespace Boffa.BoffaTheory

/-- A proof of Boffa's forward implication with ZFC as the starting theory. -/
theorem conBoffa_of_conZFC (h : ConZFC) : ConBoffa := by
  obtain ⟨M,hM,E,hz,hc⟩ := conZFC_iff.mp h
  letI : Countable M := hM
  obtain ⟨U,hU⟩ := InternalFreeUltrafilter.exists_free_ultrafilter hz hc
  exact ManuscriptAssembly.conBoffa_of_finite_tail_agreement
    (InternalTreeBranch.finite_agreement hz hc hU)

end Boffa.BoffaTheory
