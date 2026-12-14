import Boffa.InternalHierarchyTuples
import Boffa.InitialEmbeddingTermCodes
import Boffa.InternalSatisfactionLaws

/-! Absoluteness of actual instruction-program satisfaction for the
transitive constructible class, including nonstandard programs. -/
namespace Boffa.InitialEmbedding

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalFunctionRestrictions InternalUnboundedFunctions InternalOmega InternalSequenceCons
  InternalFiniteSequences InternalSatisfactionStep InternalFormulaCodes

universe u v
variable {M : Type u} {N : Type v} {E : M → M → Prop} {F : N → N → Prop}
variable (j : InitialEmbedding E F) (hm : ZFModel E) (hn : ZFModel F)
include hm hn

theorem map_restrict (f i : M) : j (restrict hm f i) = restrict hn (j f) (j i) := by
  apply restriction_unique hn ?_ (isRestriction_restrict hn _ _)
  intro z
  constructor
  · intro hz
    obtain ⟨s,hs,rfl⟩ := j.members _ _ hz
    obtain ⟨hsf,a,hai,b,hab⟩ := (mem_restrict hm s f i).mp hs
    exact ⟨(j.mem_iff _ _).mpr hsf,j a,(j.mem_iff _ _).mpr hai,j b,
      (j.orderedPair_iff hm hn _ _ _).mpr hab⟩
  · rintro ⟨hz,a,ha,b,hab⟩
    obtain ⟨s,hs,rfl⟩ := j.members f z hz
    obtain ⟨x,y,rfl,rfl,hxy⟩ := j.orderedPair_components_preimage hm hn hab
    exact (j.mem_iff _ _).mpr ((mem_restrict hm s f i).mpr
      ⟨hs,x,(j.mem_iff _ _).mp ha,y,hxy⟩)

theorem cons_iff (t x s : M) : Cons F (j t) (j x) (j s) ↔ Cons E t x s := by
  have entry (z : M) : ConsEntry F (j z) (j x) (j s) ↔ ConsEntry E z x s := by
    rw [consEntry_iff hm,consEntry_iff hn,← j.map_empty hm hn,← j.map_orderedPair hm hn]
    refine or_congr ⟨fun h => j.injective h,congrArg j.toFun⟩ ⟨?_,?_⟩
    · rintro ⟨k,y,h,e⟩
      obtain ⟨a,b,rfl,rfl,hab⟩ := j.rel_components_preimage hm hn h
      rw [← j.map_succ hm hn,← j.map_orderedPair hm hn] at e
      exact ⟨a,b,hab,j.injective e⟩
    · rintro ⟨a,b,hab,e⟩
      exact ⟨j a,j b,(j.rel_iff hm hn _ _ _).mpr hab,by
        rw [← j.map_succ hm hn,← j.map_orderedPair hm hn,e]⟩
  constructor
  · exact fun h z => (j.mem_iff z t).symm.trans ((h (j z)).trans (entry z))
  · intro h z
    refine ⟨?_,?_⟩
    · intro hz
      obtain ⟨a,ha,rfl⟩ := j.members t z hz
      exact (entry a).mpr ((h a).mp ha)
    · intro hz
      have pre : ∃ a, z = j a := by
        rcases (consEntry_iff hn z (j x) (j s)).mp hz with h₀ | ⟨a,b,hab,e⟩
        · rw [← j.map_empty hm hn,← j.map_orderedPair hm hn] at h₀
          exact ⟨_,h₀⟩
        · obtain ⟨k,y,rfl,rfl,_⟩ := j.rel_components_preimage hm hn hab
          rw [← j.map_succ hm hn,← j.map_orderedPair hm hn] at e
          exact ⟨_,e⟩
      obtain ⟨a,rfl⟩ := pre
      exact (j.mem_iff a t).mpr ((h a).mpr ((entry a).mp hz))

theorem lookup_iff (h i s : M) : Lookup F (j h) (j i) (j s) ↔ Lookup E h i s := by
  constructor
  · rintro ⟨V,hiV,hsV⟩
    obtain ⟨i',W,_,rfl,_⟩ := j.rel_components_preimage hm hn hiV
    exact ⟨W,(j.rel_iff hm hn _ _ _).mp hiV,(j.mem_iff _ _).mp hsV⟩
  · exact fun ⟨V,hiV,hsV⟩ => ⟨j V,(j.rel_iff hm hn _ _ _).mpr hiV,(j.mem_iff _ _).mpr hsV⟩

theorem holdsStep_iff (inst h A s : M) :
    HoldsStep F (j inst) (j h) (j A) (j s) ↔ HoldsStep E inst h A s := by
  have eqAt a b : EqualAt F (j s) (j a) (j b) ↔ EqualAt E s a b := by
    constructor
    · rintro ⟨x,ha,hb⟩
      obtain ⟨a',y,_,rfl,_⟩ := j.rel_components_preimage hm hn ha
      exact ⟨y,(j.rel_iff hm hn _ _ _).mp ha,(j.rel_iff hm hn _ _ _).mp hb⟩
    · exact fun ⟨x,ha,hb⟩ => ⟨j x,(j.rel_iff hm hn _ _ _).mpr ha,(j.rel_iff hm hn _ _ _).mpr hb⟩
  have memAt a b : MemberAt F (j s) (j a) (j b) ↔ MemberAt E s a b := by
    constructor
    · rintro ⟨x,y,ha,hb,hxy⟩
      obtain ⟨a',x',_,rfl,_⟩ := j.rel_components_preimage hm hn ha
      obtain ⟨b',y',_,rfl,_⟩ := j.rel_components_preimage hm hn hb
      exact ⟨x',y',(j.rel_iff hm hn _ _ _).mp ha,(j.rel_iff hm hn _ _ _).mp hb,(j.mem_iff _ _).mp hxy⟩
    · exact fun ⟨x,y,ha,hb,hxy⟩ =>
        ⟨j x,j y,(j.rel_iff hm hn _ _ _).mpr ha,(j.rel_iff hm hn _ _ _).mpr hb,(j.mem_iff _ _).mpr hxy⟩
  have univ a : UniversalAt F (j A) (j h) (j a) (j s) ↔ UniversalAt E A h a s := by
    constructor
    · intro hu x hx
      obtain ⟨t,ht,V,haV,htV⟩ := hu (j x) ((j.mem_iff x A).mpr hx)
      obtain ⟨a',W,_,rfl,_⟩ := j.rel_components_preimage hm hn haV
      obtain ⟨q,hq,rfl⟩ := j.members W t htV
      exact ⟨q,(j.cons_iff hm hn _ _ _).mp ht,W,(j.rel_iff hm hn _ _ _).mp haV,hq⟩
    · intro hu x hx
      obtain ⟨y,hy,rfl⟩ := j.members A x hx
      obtain ⟨t,ht,he⟩ := hu y hy
      exact ⟨j t,(j.cons_iff hm hn _ _ _).mpr ht,(j.lookup_iff hm hn _ _ _).mpr he⟩
  have bridge a b :
      ((Opcode F 1 (j inst) (j a) (j b) ∧ EqualAt F (j s) (j a) (j b)) ∨
       (Opcode F 2 (j inst) (j a) (j b) ∧ MemberAt F (j s) (j a) (j b)) ∨
       (Opcode F 3 (j inst) (j a) (j b) ∧ (Lookup F (j h) (j a) (j s) → Lookup F (j h) (j b) (j s))) ∨
       (Opcode F 4 (j inst) (j a) (j b) ∧ UniversalAt F (j A) (j h) (j a) (j s))) ↔
      ((Opcode E 1 inst a b ∧ EqualAt E s a b) ∨
       (Opcode E 2 inst a b ∧ MemberAt E s a b) ∨
       (Opcode E 3 inst a b ∧ (Lookup E h a s → Lookup E h b s)) ∨
       (Opcode E 4 inst a b ∧ UniversalAt E A h a s)) := by
    simp only [j.opcode_iff hm hn,eqAt,memAt,j.lookup_iff hm hn,univ]
  constructor
  · rintro ⟨a,b,he⟩
    have pre : ∃ x y, a = j x ∧ b = j y := by
      rcases he with h₁ | h₂ | h₃ | h₄
      · obtain ⟨x,y,hx,hy⟩ := j.opcode_data_preimage hm hn 1 h₁.1
        exact ⟨x,y,hx,hy⟩
      · obtain ⟨x,y,hx,hy⟩ := j.opcode_data_preimage hm hn 2 h₂.1
        exact ⟨x,y,hx,hy⟩
      · obtain ⟨x,y,hx,hy⟩ := j.opcode_data_preimage hm hn 3 h₃.1
        exact ⟨x,y,hx,hy⟩
      · obtain ⟨x,y,hx,hy⟩ := j.opcode_data_preimage hm hn 4 h₄.1
        exact ⟨x,y,hx,hy⟩
    obtain ⟨x,y,rfl,rfl⟩ := pre
    exact ⟨x,y,(bridge x y).mp he⟩
  · exact fun ⟨a,b,h⟩ => ⟨j a,j b,(bridge a b).mpr h⟩

theorem map_truthOperation {inst h V A S : M} (hop : TruthOperation E inst h V A S) :
    TruthOperation F (j inst) (j h) (j V) (j A) (j S) := by
  intro s
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := j.members V s hv
    obtain ⟨hs,ht⟩ := (hop x).mp hx
    exact ⟨(j.mem_iff _ _).mpr hs,(j.holdsStep_iff hm hn _ _ _ _).mpr ht⟩
  · rintro ⟨hs,ht⟩
    obtain ⟨x,hx,rfl⟩ := j.members S s hs
    exact (j.mem_iff _ _).mpr ((hop x).mpr ⟨hx,(j.holdsStep_iff hm hn _ _ _ _).mp ht⟩)

theorem map_truthSet (hseq : ∀ A : M, j (finiteSequences hm A) = finiteSequences hn (j A))
    {A p V : M} (hV : InternalSetSatisfaction.IsTruthSet E A p V) :
    InternalSetSatisfaction.IsTruthSet F (j A) (j p) (j V) := by
  open InternalSetSatisfaction InternalProgramEvaluation in
  obtain ⟨n,S,hnat,hS,i,hi,f,hf,hif⟩ := hV
  have hS' : IsValuationSet F (j S) (j A) :=
    (isValuationSet_iff_eq hn _ _).mpr
      (((isValuationSet_iff_eq hm S A).mp hS) ▸ hseq A)
  refine ⟨j n,j S,(j.natural_iff hm hn n).mpr hnat,hS',j i,
    (j.successor_iff hm hn n i).mpr hi,j f,?_,(j.rel_iff hm hn _ _ _).mpr hif⟩
  obtain ⟨hp,hfun,hstep⟩ := (evaluation_iff hm operationFormula (parameters A S) p n f).mp hf
  apply (evaluation_iff hn operationFormula (parameters (j A) (j S)) (j p) (j n) (j f)).mpr
  refine ⟨(j.functionOn_iff hm hn p n).mpr hp,(j.functionOn_iff hm hn f n).mpr hfun,?_⟩
  intro k y hk hy
  obtain ⟨l,_,rfl⟩ := j.members n k hk
  obtain ⟨l',z,_,rfl,_⟩ := j.rel_components_preimage hm hn hy
  obtain ⟨inst,hinst,hop⟩ := hstep l z ((j.mem_iff _ _).mp hk) ((j.rel_iff hm hn _ _ _).mp hy)
  refine ⟨j inst,(j.rel_iff hm hn _ _ _).mpr hinst,(operation_iff _ _ _ _ _).mpr ?_⟩
  rw [← j.map_restrict hm hn]
  exact j.map_truthOperation hm hn ((operation_iff _ _ _ _ _).mp hop)

theorem sat_iff (hseq : ∀ A : M, j (finiteSequences hm A) = finiteSequences hn (j A))
    {A p s : M} (hp : IsCode E p) :
    InternalSetSatisfaction.Sat F (j A) (j p) (j s) ↔ InternalSetSatisfaction.Sat E A p s := by
  obtain ⟨V,hV,_⟩ := InternalSetDefinability.code_exists_unique_truthSet hm A hp
  exact (InternalSetSatisfaction.sat_iff_mem hn (j.map_truthSet hm hn hseq hV) (j s)).trans
    ((j.mem_iff _ _).trans (InternalSetSatisfaction.sat_iff_mem hm hV s).symm)

end Boffa.InitialEmbedding

namespace Boffa.InitialEmbedding

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalFunctionRestrictions InternalUnboundedFunctions InternalOmega InternalSequenceCons
  InternalFiniteSequences InternalFormulaCodes InternalTransitiveClosure
  InternalSetDefinability InternalSatisfactionHierarchy InternalDefinabilityHierarchy

universe u v
variable {M : Type u} {N : Type v} {E : M → M → Prop} {F : N → N → Prop}
variable (j : InitialEmbedding E F) (hm : ZFModel E) (hn : ZFModel F)
variable (hseq : ∀ A : M, j (finiteSequences hm A) = finiteSequences hn (j A))

include hseq in
theorem finiteSequence_preimage {A : M} {s : N} (hs : IsFiniteSequence F s (j A)) :
    ∃ t, IsFiniteSequence E t A ∧ s = j t := by
  have hs' := (mem_finiteSequences hn _ _).mpr hs
  rw [← hseq] at hs'
  obtain ⟨t,ht,rfl⟩ := j.members _ _ hs'
  exact ⟨t,(mem_finiteSequences hm A t).mp ht,rfl⟩

include hseq in
theorem code_preimage {p : N} (hp : IsCode F p) : ∃ e, IsCode E e ∧ p = j e := by
  have hs := code_finiteSequence hn hp
  rw [← j.map_instructionSet hm hn] at hs
  obtain ⟨e,_,rfl⟩ := j.finiteSequence_preimage hm hn hseq hs
  exact ⟨e,(j.code_iff hm hn e).mp hp,rfl⟩

include hseq in
theorem map_defines {A e s X : M} (he : IsCode E e) (hs : IsFiniteSequence E s A)
    (hX : Defines E A e s X) : Defines F (j A) (j e) (j s) (j X) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := j.members X x hx
    obtain ⟨hyA,t,hc,ht⟩ := (hX y).mp hy
    exact ⟨(j.mem_iff _ _).mpr hyA,j t,(j.cons_iff hm hn _ _ _).mpr hc,
      (j.sat_iff hm hn hseq he).mpr ht⟩
  · rintro ⟨hx,t,hc,ht⟩
    obtain ⟨y,hy,rfl⟩ := j.members A x hx
    obtain ⟨q,_,rfl⟩ := j.finiteSequence_preimage hm hn hseq
      (cons_finiteSequence hn ((j.finiteSequence_iff hm hn s A).mpr hs)
        ((j.mem_iff y A).mpr hy) hc)
    exact (j.mem_iff _ _).mpr ((hX y).mpr ⟨hy,q,(j.cons_iff hm hn _ _ _).mp hc,
      (j.sat_iff hm hn hseq he).mp ht⟩)

include hseq in
theorem map_Def (A : M) : j (Def hm A) = Def hn (j A) := by
  apply hn.extensionality
  intro X
  constructor
  · intro h
    obtain ⟨Y,hY,rfl⟩ := j.members _ _ h
    obtain ⟨e,he,s,hs,hD⟩ := (mem_Def hm A Y).mp hY
    exact (mem_Def hn _ _).mpr ⟨j e,(j.code_iff hm hn e).mpr he,j s,
      (j.finiteSequence_iff hm hn s A).mpr hs,j.map_defines hm hn hseq he hs hD⟩
  · intro h
    obtain ⟨e,he,s,hs,hD⟩ := (mem_Def hn _ _).mp h
    obtain ⟨p,hp,rfl⟩ := j.code_preimage hm hn hseq he
    obtain ⟨t,ht,rfl⟩ := j.finiteSequence_preimage hm hn hseq hs
    let Y := definedSubset hm A p t
    have hY : Defines E A p t Y := definedSubset_defines hm A p t
    have eX : X = j Y := defines_unique hn hD (j.map_defines hm hn hseq hp ht hY)
    exact eX.symm ▸ (j.mem_iff _ _).mpr ((mem_Def hm A Y).mpr ⟨p,hp,t,ht,hY⟩)

theorem empty_base_eq {W : Type*} {G : W → W → Prop} (h : ZFModel G) :
    transitiveClosure h (singleton h (empty h)) = singleton h (empty h) :=
  transitiveClosure_eq_of_transitive h (by
    intro a ha b hb
    obtain rfl := (mem_singleton h _ _).mp ha
    exact (mem_empty h b hb).elim)

include hm hn in
theorem map_empty_base {y : M} (hy : IsBase E (empty hm) y) : IsBase F (j (empty hm)) (j y) := by
  have eq := ((isBase_iff_eq hm _ _).mp hy).trans (empty_base_eq hm)
  rw [j.map_empty hm hn,eq,j.map_singleton hm hn,j.map_empty hm hn,isBase_iff_eq hn,empty_base_eq hn]

include hm hn in
theorem map_limitCase {i : M} (hi : LimitCase E i) : LimitCase F (j i) := by
  refine ⟨?_,?_⟩
  · intro he
    apply hi.1
    intro x hx
    exact he (j x) ((j.mem_iff x i).mpr hx)
  · rintro ⟨k,hk⟩
    obtain ⟨l,_,rfl⟩ := j.members i k (successor_mem hk)
    exact hi.2 ⟨l,(j.successor_iff hm hn i l).mp hk⟩

include hm hn in
theorem map_historyUnion {i f y : M} (hy : IsHistoryUnion E i f y) :
    IsHistoryUnion F (j i) (j f) (j y) := by
  intro x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := j.members y x hx
    obtain ⟨k,hk,b,hb,hzb⟩ := (hy z).mp hz
    exact ⟨j k,(j.mem_iff _ _).mpr hk,j b,(j.rel_iff hm hn _ _ _).mpr hb,(j.mem_iff _ _).mpr hzb⟩
  · rintro ⟨k,hk,b,hb,hxb⟩
    obtain ⟨l,hl,rfl⟩ := j.members i k hk
    obtain ⟨l',b',_,rfl,_⟩ := j.rel_components_preimage hm hn hb
    obtain ⟨z,hz,rfl⟩ := j.members b' x hxb
    exact (j.mem_iff _ _).mpr ((hy z).mpr ⟨l,hl,b',(j.rel_iff hm hn _ _ _).mp hb,hz⟩)

include hseq in
theorem map_empty_hierarchy {I f : M} (hf : InternalSatisfactionHierarchy.IsHierarchy E (empty hm) f I) :
    InternalSatisfactionHierarchy.IsHierarchy F (j (empty hm)) (j f) (j I) := by
  obtain ⟨hfun,hnext⟩ := (InternalSatisfactionHierarchy.isHierarchy_iff hm _ _ _).mp hf
  apply (InternalSatisfactionHierarchy.isHierarchy_iff hn _ _ _).mpr
  refine ⟨(j.functionOn_iff hm hn _ _).mpr hfun,?_⟩
  intro k hk y hky
  obtain ⟨l,hl,rfl⟩ := j.members I k hk
  obtain ⟨l',z,_,rfl,_⟩ := j.rel_components_preimage hm hn hky
  rcases hnext l hl z ((j.rel_iff hm hn _ _ _).mp hky) with ⟨he,hb⟩ | ⟨i,b,hs,hrel,hDef⟩ | ⟨hl',hu⟩
  · refine Or.inl ⟨?_,j.map_empty_base hm hn hb⟩
    rw [empty_unique hm he,j.map_empty hm hn]
    exact mem_empty hn
  · refine Or.inr (Or.inl ⟨j i,j b,(j.successor_iff hm hn _ _).mpr hs,
      (j.rel_iff hm hn _ _ _).mpr hrel,?_⟩)
    have eq : z = Def hm b := (InternalDefinability.isDefSat_iff_eq hm _ _ _ _).mp hDef
    change InternalDefinability.IsDefSat F InternalSetSatisfaction.satFormula (codes hn) (j b) (j z)
    rw [eq,j.map_Def hm hn hseq]
    exact InternalDefinability.defSat_isDefSat hn _ _ _
  · exact Or.inr (Or.inr ⟨j.map_limitCase hm hn hl',j.map_historyUnion hm hn hu⟩)

include hseq in
theorem map_empty_level {α V : M} (hV : InternalSatisfactionHierarchy.IsLevel E (empty hm) α V) :
    InternalSatisfactionHierarchy.IsLevel F (j (empty hm)) (j α) (j V) := by
  obtain ⟨hα,I,f,hs,hf,hrel⟩ := (InternalSatisfactionHierarchy.isLevel_iff hm _ _ _).mp hV
  have hpres := j.map_empty_hierarchy hm hn hseq
    ((InternalSatisfactionHierarchy.isHierarchy_iff hm _ _ _).mpr hf)
  exact (InternalSatisfactionHierarchy.isLevel_iff hn _ _ _).mpr
    ⟨j.map_isOrdinal hα,j I,j f,(j.successor_iff hm hn _ _).mpr hs,
      (InternalSatisfactionHierarchy.isHierarchy_iff hn _ _ _).mp hpres,
      (j.rel_iff hm hn _ _ _).mpr hrel⟩

end Boffa.InitialEmbedding

namespace Boffa.InternalHierarchyZF

open MembershipLanguage InternalSets InternalOrdinals InternalSatisfactionHierarchy
  InternalConstructibleClass InternalTupleDomains InternalHierarchyTuples InitialEmbedding

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

/-- The empty-seed inner model computes the same constructible levels. -/
theorem inner_empty_level (α : M) (hα : IsOrdinal E α) :
    ∃ V : Inner E (empty hz), IsLevel E (empty hz) α V.val ∧
      IsLevel (innerMem E (empty hz)) (empty (zfModel hz (empty hz)))
        ⟨α,contains_ordinals hz (empty hz) α hα⟩ V := by
  let L := empty hz
  let J := innerMem E L
  let hJ := zfModel hz L
  let j := hierarchyInclusion hz L
  let a : Inner E L := ⟨α,contains_ordinals hz L α hα⟩
  obtain ⟨V,hV,_⟩ := exists_unique_level hJ (empty hJ) ((ordinal_iff hz L a).mpr hα)
  have hv := j.map_empty_level hJ hz (tuples_eq hz L) hV
  rw [j.map_empty hJ hz] at hv
  exact ⟨V,hv,hV⟩

theorem inner_empty_constructible (x : Inner E (empty hz)) :
    InHierarchy (innerMem E (empty hz)) (empty (zfModel hz (empty hz))) x := by
  obtain ⟨α,V,hV,hx⟩ := x.property
  obtain ⟨W,hW,hJW⟩ := inner_empty_level hz α (isOrdinal_of_isLevel hV)
  refine ⟨_,W,hJW,?_⟩
  change E x.val W.val
  exact level_unique hz hV hW ▸ hx

end Boffa.InternalHierarchyZF
