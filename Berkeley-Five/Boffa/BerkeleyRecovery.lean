import Boffa.BerkeleyAgreement

/-! Section 8. The input family is a graph inside N, not an external
sequence of sets. We construct a second internal graph by Replacement
and use both coding maps on each arrow. -/
namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalRelationOperations
  InternalSets InternalUnboundedFunctions InternalSequenceOrder ScottCardinals

variable {M : Type} {E : M → M → Prop}

/-- Equation (3). The coding maps must themselves belong to N. -/
def Codes (E : M → M → Prop) (hz : ZFModel E) (A B : M) : Prop :=
  ∃ u q, IsInjection E u B (power hz A) ∧ IsFunction E q B (power hz A) ∧
    ∀ z, E z (power hz A) → ∃ x, Rel E q x z

def Along (E : M → M → Prop) (hz : ZFModel E) (S X : M) : Prop :=
  ∀ s t A B, E s S → E t S → Tail E hz s t → Rel E X s A → Rel E X t B → Codes E hz A B

def valueFormula : Formula 3 :=
  .exists_ <| .exists_ <| .and (relAt 4 2 1) <|
    .and (powerFormula.rename (binaryVars 1 0)) (scottFormula.rename (binaryVars 0 3))

theorem value_spec (hz : ZFModel E) (X s c : M) :
    Realize E valueFormula (extend s (extend c (fun _ : Fin 1 => X))) ↔
    ∃ A, Rel E X s A ∧ Scott E (power hz A) c := by
  simp only [valueFormula, realize_exists, realize_and, realize_relAt, realize_rename,
    power_spec, scott_spec]
  change (∃ A p, Rel E X s A ∧ IsPowerset E A p ∧ Scott E p c) ↔ _
  constructor
  · rintro ⟨A,p,h,hp,hc⟩
    exact ⟨A,h,power_unique hz hp ▸ hc⟩
  · rintro ⟨A,h,hc⟩
    exact ⟨A,_,h,fun z => mem_power hz z A,hc⟩

theorem scott_family (hz : ZFModel E) {S X : M} (hx : IsFunctionOn E X S) :
    ∃ F, IsFunctionOn E F S ∧
      ∀ s c, Rel E F s c ↔ E s S ∧ ∃ A, Rel E X s A ∧ Scott E (power hz A) c := by
  let p : Fin 1 → M := fun _ => X
  have hu : ∀ s, E s S → ∃! c, Realize E valueFormula (extend s (extend c p)) := by
    intro s hs
    obtain ⟨A,ha⟩ := hx.2.2 s hs
    obtain ⟨c,hc⟩ := exists_scott hz (power hz A)
    refine ⟨c,(value_spec hz X s c).mpr ⟨A,ha,hc⟩,?_⟩
    intro d hd
    obtain ⟨B,hb,hd'⟩ := (value_spec hz X s d).mp hd
    rw [hx.2.1 s B A hb ha] at hd'
    exact ScottCardinals.unique hz hd' hc
  obtain ⟨C,hC⟩ := hz.replacement 1 valueFormula p S hu
  have hf : IsFunction E (graph hz valueFormula p S C) S C := by
    apply graph_function_of_unique
    intro s hs
    obtain ⟨c,hc,huc⟩ := hu s hs
    exact ⟨c,⟨(hC c).mpr ⟨s,hs,hc⟩,hc⟩,fun d hd => huc d hd.2⟩
  refine ⟨_,functionOn_of_function hf,fun s c => ?_⟩
  rw [rel_graph,← value_spec hz X s c]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hC c).mpr ⟨s,h.1,h.2⟩,h.2⟩⟩

/-- Build F(s) = |P(X_s)|. The power operation below is computed by E. -/
theorem recover (hz : ZFModel E) {S X : M} (hx : IsFunctionOn E X S)
    (h : Along E hz S X) : ∃ F, Assignment E hz S F := by
  obtain ⟨F,hF,hread⟩ := scott_family hz hx
  refine ⟨F,hF,?_,?_⟩
  · intro s c _ hc
    obtain ⟨_,A,_,ha⟩ := (hread s c).mp hc
    exact ⟨_,ha⟩
  · intro s t c d hs ht hst hc hd
    obtain ⟨_,A,ha,hc'⟩ := (hread s c).mp hc
    obtain ⟨_,B,hb,hd'⟩ := (hread t d).mp hd
    obtain ⟨u,q,hu,hq,ho⟩ := h s t A B hs ht hst ha hb
    exact ⟨power hz A,power hz (power hz A),hc',fun z => mem_power hz z _,
      ScottCardinals.congr hz (power_equip hz hu hq ho) hd'⟩

theorem shift_of_codes (hz : ZFModel E) {S X : M} (hm : Monochrome E hz S)
    (hx : IsFunctionOn E X S) (h : Along E hz S X) : BoffaTheory.CountableShift := by
  obtain ⟨F,hF⟩ := recover hz hx h
  exact lemma_one hz hm hF

end Berkeley
