import Boffa.InternalParameterizedTerms

/-!
# Separate seed values from actual finite term programs

Each source leaf at node i is recoded as a symbolic leaf i. Applications
are unchanged. An actual table on the same finite domain stores the seed
value at leaf nodes and the empty set at application nodes. Replacement
constructs both graphs, and actual substitution recovers the entire source
program exactly. This does not claim that the seed values are ground data.
-/

namespace Boffa.InternalTermRecoding

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFormulaCodes InternalFiniteSequences InternalOrdinals InternalOmega
  InternalFunctionUpdates InternalUnboundedFunctions InternalRelationOperations
  InternalTermInstructions InternalTermSubstitution

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Replacement constructs an unbounded-output graph of a fixed formula. -/
theorem exists_functionGraph (hZF : ZFModel E) {k : ℕ} (φ : Formula (k + 2))
    (params : Fin k → M) (D : M)
    (htotal : ∀ i : M, E i D → ∃! c : M, Realize E φ (extend i (extend c params))) :
    ∃ g : M, IsFunctionOn E g D ∧ ∀ i c : M,
      Rel E g i c ↔ E i D ∧ Realize E φ (extend i (extend c params)) := by
  obtain ⟨R, hR⟩ := hZF.replacement k φ params D htotal
  let g := graph hZF φ params D R
  have hg : IsFunction E g D R := by
    apply graph_function hZF φ params D R
    · intro i c d hi _ _ hc hd
      obtain ⟨x, _, hu⟩ := htotal i hi
      exact (hu c hc).trans (hu d hd).symm
    · intro i hi
      obtain ⟨c, hc, _⟩ := htotal i hi
      exact ⟨c, (hR c).mpr ⟨i, hi, hc⟩, hc⟩
  refine ⟨g, functionOn_of_function hg, ?_⟩
  intro i c
  rw [rel_graph hZF]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, (hR c).mpr ⟨i, h.1, h.2⟩, h.2⟩

def RecodeInstruction (E : M → M → Prop) (i inst c : M) : Prop :=
  (∃ x : M, Leaf E inst x ∧ Leaf E c i) ∨
  (∃ α e r : M, Apply E inst α e r ∧ c = inst)

/-- Slots `[i,inst,c]`. -/
def recodeInstructionFormula : Formula 3 :=
  (((leafAt 2 0).and (leafAt 3 1)).exists_).or
    (((applyAt 4 2 1 0).and (Formula.equal 5 4)).exists_.exists_.exists_)

@[simp] theorem realize_recodeInstructionFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E recodeInstructionFormula env ↔
      RecodeInstruction E (env 0) (env 1) (env 2) := by
  simp only [recodeInstructionFormula, realize_or, realize_exists, realize_and,
    realize_leafAt, realize_applyAt, Realize, RecodeInstruction]
  rfl

def recodeInstructionAt {n : ℕ} (i inst c : Fin n) : Formula n :=
  recodeInstructionFormula.rename (ternaryVars i inst c)

@[simp] theorem realize_recodeInstructionAt (E : M → M → Prop) {n : ℕ}
    (i inst c : Fin n) (env : Fin n → M) :
    Realize E (recodeInstructionAt i inst c) env ↔
      RecodeInstruction E (env i) (env inst) (env c) := by
  simp only [recodeInstructionAt, realize_rename, realize_recodeInstructionFormula]
  rfl

def LeafValue (E : M → M → Prop) (inst x : M) : Prop :=
  Leaf E inst x ∨ (∃ α e r : M, Apply E inst α e r ∧ IsEmpty E x)

def leafValueFormula : Formula 2 :=
  (leafAt 0 1).or (((applyAt 3 2 1 0).and
    (InternalOmega.emptyAt 4)).exists_.exists_.exists_)

@[simp] theorem realize_leafValueFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E leafValueFormula env ↔ LeafValue E (env 0) (env 1) := by
  simp only [leafValueFormula, realize_or, realize_exists, realize_and,
    realize_leafAt, realize_applyAt, InternalOmega.realize_emptyAt, LeafValue]
  rfl

def leafValueAt {n : ℕ} (inst x : Fin n) : Formula n :=
  leafValueFormula.rename (binaryVars inst x)

@[simp] theorem realize_leafValueAt (E : M → M → Prop) {n : ℕ}
    (inst x : Fin n) (env : Fin n → M) :
    Realize E (leafValueAt inst x) env ↔ LeafValue E (env inst) (env x) := by
  simp only [leafValueAt, realize_rename, realize_leafValueFormula]
  rfl

theorem recodeInstruction_unique (hZF : ZFModel E) {i inst c d : M}
    (hc : RecodeInstruction E i inst c) (hd : RecodeInstruction E i inst d) : c = d := by
  rcases hc with ⟨x, hx, hc⟩ | ⟨α, e, r, hi, rfl⟩
  · rcases hd with ⟨y, _, hd⟩ | ⟨α, e, r, hi, _⟩
    · exact ((leaf_iff_eq hZF c i).mp hc).trans ((leaf_iff_eq hZF d i).mp hd).symm
    · exact False.elim (leaf_not_apply hZF hx hi)
  · rcases hd with ⟨x, hx, _⟩ | ⟨β, d, s, _, rfl⟩
    · exact False.elim (leaf_not_apply hZF hx hi)
    · rfl

theorem leafValue_unique (hZF : ZFModel E) {inst x y : M}
    (hx : LeafValue E inst x) (hy : LeafValue E inst y) : x = y := by
  rcases hx with hx | ⟨α, e, r, hi, hx⟩
  · rcases hy with hy | ⟨α, e, r, hi, _⟩
    · exact leaf_unique hZF hx hy
    · exact False.elim (leaf_not_apply hZF hx hi)
  · rcases hy with hy | ⟨β, d, s, _, hy⟩
    · exact False.elim (leaf_not_apply hZF hy hi)
    · exact (empty_unique hZF hx).trans (empty_unique hZF hy).symm

theorem exists_recodeInstruction (hZF : ZFModel E) {B n i inst : M}
    (hvalid : ValidAt E B i inst) (hi : E i n) :
    ∃ c : M, RecodeInstruction E i inst c ∧ ValidAt E n i c := by
  rcases hvalid with ⟨x, hx, _⟩ | ⟨α, e, r, ha, hα, he, hr⟩
  · exact ⟨leaf hZF i, Or.inl ⟨x, hx, leaf_spec hZF i⟩,
      Or.inl ⟨i, leaf_spec hZF i, hi⟩⟩
  · exact ⟨inst, Or.inr ⟨α, e, r, ha, rfl⟩,
      Or.inr ⟨α, e, r, ha, hα, he, hr⟩⟩

theorem exists_leafValue (hZF : ZFModel E) {B i inst : M}
    (hvalid : ValidAt E B i inst) :
    ∃ x : M, LeafValue E inst x ∧ E x (insert hZF (empty hZF) B) := by
  rcases hvalid with ⟨x, hx, hxB⟩ | ⟨α, e, r, ha, _, _, _⟩
  · exact ⟨x, Or.inl hx, (mem_insert hZF _ _ _).mpr (Or.inr hxB)⟩
  · exact ⟨empty hZF, Or.inr ⟨α, e, r, ha, fun z => mem_empty hZF z⟩,
      (mem_insert hZF _ _ _).mpr (Or.inl rfl)⟩

theorem recode_substitute (hZF : ZFModel E) {v i inst c x : M}
    (hc : RecodeInstruction E i inst c) (hx : LeafValue E inst x) (hv : Rel E v i x) :
    Substitute E v c inst := by
  rcases hc with ⟨y, hy, hc⟩ | ⟨α, e, r, hi, rfl⟩
  · rcases hx with hx | ⟨α, e, r, hi, _⟩
    · exact Or.inl ⟨i, x, hc, hv, hx⟩
    · exact False.elim (leaf_not_apply hZF hy hi)
  · exact Or.inr ⟨α, e, r, hi, rfl⟩

/-- Replacement slots `[i,c,p]`. -/
def recodeRelFormula : Formula 3 :=
  ((relAt 3 1 0).and (recodeInstructionAt 1 0 2)).exists_

@[simp] theorem realize_recodeRelFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E recodeRelFormula env ↔
      ∃ inst : M, Rel E (env 2) (env 0) inst ∧ RecodeInstruction E (env 0) inst (env 1) := by
  simp only [recodeRelFormula, realize_exists, realize_and,
    realize_relAt, realize_recodeInstructionAt]
  rfl

def tableRelFormula : Formula 3 :=
  ((relAt 3 1 0).and (leafValueAt 0 2)).exists_

@[simp] theorem realize_tableRelFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E tableRelFormula env ↔
      ∃ inst : M, Rel E (env 2) (env 0) inst ∧ LeafValue E inst (env 1) := by
  simp only [tableRelFormula, realize_exists, realize_and, realize_relAt, realize_leafValueAt]
  rfl

/-- Both resulting graphs are actual objects, on the same entire internal domain. -/
theorem exists_recoding (hZF : ZFModel E) {B p n : M}
    (hp : InternalTermInstructions.IsProgram E B p n) :
    ∃ t v : M, InternalTermInstructions.IsProgram E n t n ∧
      IsFunction E v n (insert hZF (empty hZF) B) ∧ Substitution E v t p n := by
  have htTotal : ∀ i : M, E i n → ∃! c : M,
      Realize E recodeRelFormula (extend i (extend c (fun _ : Fin 1 => p))) := by
    intro i hi
    obtain ⟨inst, hip⟩ := hp.2.1.2.2 i hi
    obtain ⟨c, hc, _⟩ := exists_recodeInstruction hZF (hp.2.2 i inst hip) hi
    refine ⟨c, (realize_recodeRelFormula E _).mpr ⟨inst, hip, hc⟩, ?_⟩
    intro d hd
    obtain ⟨inst', hip', hd⟩ := (realize_recodeRelFormula E _).mp hd
    have heq := hp.2.1.2.1 i inst' inst hip' hip
    subst inst'
    exact recodeInstruction_unique hZF hd hc
  obtain ⟨t, ht, htRel⟩ := exists_functionGraph hZF recodeRelFormula
    (fun _ : Fin 1 => p) n htTotal
  have htRel' : ∀ i c : M, Rel E t i c ↔
      E i n ∧ ∃ inst : M, Rel E p i inst ∧ RecodeInstruction E i inst c := by
    intro i c
    exact (htRel i c).trans (and_congr_right (fun _ => realize_recodeRelFormula E _))
  have hvTotal : ∀ i : M, E i n → ∃! x : M,
      Realize E tableRelFormula (extend i (extend x (fun _ : Fin 1 => p))) := by
    intro i hi
    obtain ⟨inst, hip⟩ := hp.2.1.2.2 i hi
    obtain ⟨x, hx, _⟩ := exists_leafValue hZF (hp.2.2 i inst hip)
    refine ⟨x, (realize_tableRelFormula E _).mpr ⟨inst, hip, hx⟩, ?_⟩
    intro y hy
    obtain ⟨inst', hip', hy⟩ := (realize_tableRelFormula E _).mp hy
    have heq := hp.2.1.2.1 i inst' inst hip' hip
    subst inst'
    exact leafValue_unique hZF hy hx
  obtain ⟨v, hv, hvRel⟩ := exists_functionGraph hZF tableRelFormula
    (fun _ : Fin 1 => p) n hvTotal
  have hvRel' : ∀ i x : M, Rel E v i x ↔
      E i n ∧ ∃ inst : M, Rel E p i inst ∧ LeafValue E inst x := by
    intro i x
    exact (hvRel i x).trans (and_congr_right (fun _ => realize_tableRelFormula E _))
  have htv : ∀ i inst c : M, Rel E p i inst → Rel E t i c → Substitute E v c inst := by
    intro i inst c hip hit
    obtain ⟨hi, inst', hip', hc⟩ := (htRel' i c).mp hit
    have heq := hp.2.1.2.1 i inst' inst hip' hip
    subst inst'
    obtain ⟨x, hix⟩ := hv.2.2 i hi
    obtain ⟨_, inst', hip', hx⟩ := (hvRel' i x).mp hix
    have heq := hp.2.1.2.1 i inst' inst hip' hip
    subst inst'
    exact recode_substitute hZF hc hx hix
  have hvalidt : InternalTermInstructions.IsProgram E n t n := by
    refine ⟨hp.1, ht, ?_⟩
    intro i c hic
    obtain ⟨hi, inst, hip, hc⟩ := (htRel' i c).mp hic
    obtain ⟨d, hd, hvalid⟩ := exists_recodeInstruction hZF (hp.2.2 i inst hip) hi
    exact (recodeInstruction_unique hZF hd hc) ▸ hvalid
  have hvalidv : IsFunction E v n (insert hZF (empty hZF) B) := by
    refine ⟨⟨?_, hv.2.1⟩, hv.2.2⟩
    intro z hz
    obtain ⟨i, hi, x, hpair⟩ := hv.1 z hz
    obtain ⟨_, inst, hip, hx⟩ := (hvRel' i x).mp ⟨z, hpair, hz⟩
    obtain ⟨y, hy, hyB⟩ := exists_leafValue hZF (hp.2.2 i inst hip)
    exact ⟨i, hi, x, (leafValue_unique hZF hy hx) ▸ hyB, hpair⟩
  refine ⟨t, v, hvalidt, hvalidv, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨i, hi, inst, hpair⟩ := hp.2.1.1 z hz
    obtain ⟨c, hic⟩ := ht.2.2 i hi
    exact ⟨i, c, inst, hi, hic, htv i inst c ⟨z, hpair, hz⟩ hic, hpair⟩
  · rintro ⟨i, c, inst, hi, hic, hs, hpair⟩
    obtain ⟨inst', hip⟩ := hp.2.1.2.2 i hi
    have heq := substitute_unique hZF hv.2.1 (htv i inst' c hip hic) hs
    subst inst'
    exact ((isOrderedPair_iff hZF z i inst).mp hpair).symm ▸
      (rel_iff_mem_orderedPair hZF p i inst).mp hip

theorem recoded_program_omega (hZF : ZFModel E) {n t : M}
    (ht : InternalTermInstructions.IsProgram E n t n) :
    InternalTermInstructions.IsProgram E (omega hZF) t n :=
  InternalParameterizedTerms.program_seed_mono ht
    ((omega_isOrdinal hZF).1 n ((mem_omega hZF n).mpr ht.1))

theorem exists_parameterized_nodeValue (hZF : ZFModel E) {A B p n i x : M}
    (hx : InternalTermEvaluation.NodeValue E A B p n i x) :
    ∃ t v : M, InternalTermInstructions.IsProgram E (omega hZF) t n ∧
      IsFunction E v n (insert hZF (empty hZF) B) ∧
      InternalParameterizedTerms.NodeValue E A (insert hZF (empty hZF) B) n v t n i x := by
  obtain ⟨f, hf, hix⟩ := hx
  obtain ⟨t, v, ht, hv, hp⟩ := exists_recoding hZF hf.1
  have hBC : Subset E B (insert hZF (empty hZF) B) :=
    fun y hy => (mem_insert hZF _ _ _).mpr (Or.inr hy)
  exact ⟨t, v, recoded_program_omega hZF ht, hv,
    InternalParameterizedTerms.nodeValue_of_substitution hv ht hp
      ⟨f, InternalParameterizedTerms.evaluation_seed_mono hZF hf hBC, hix⟩⟩

end Boffa.InternalTermRecoding
