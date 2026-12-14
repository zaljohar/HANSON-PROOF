import Boffa.HomogeneityBase

/-!
# Simultaneous extension by a whole construction stage

The new vertices may range over an arbitrary set of colors. Their source
colors, finite predecessor sets, and natural copy tags provide an injective
placement into one fresh target stage; no enumeration of the color set is used.
-/

namespace Boffa.StagedGraph.BoundedMatch

universe u
variable {Color : Type u} {compatible : Color → Color → Prop}
variable {A B : Finset (Vertex compatible)}

/-- The as-yet-unmatched vertices at one source stage. -/
def New (p : BoundedMatch A B) (n : ℕ) :=
  {x : Vertex compatible // stage x = n ∧ ¬ p.Dom x}

/-- All possible neighbors in the old domain: designated predecessors, and
neighbors among the finitely many original exceptions to predecessor closure. -/
noncomputable def matchedNeighbors (_p : BoundedMatch A B) (x : Vertex compatible) :
    Finset (Vertex compatible) := by
  classical
  exact predecessors x ∪ A.filter (Adj x)

theorem matchedNeighbors_dom (p : BoundedMatch A B) (n : ℕ)
    (cover : ∀ x, stage x < n → p.Dom x) (x : p.New n)
    {y : Vertex compatible} (hy : y ∈ p.matchedNeighbors x.val) : p.Dom y := by
  classical
  rcases Finset.mem_union.mp hy with hy | hy
  · apply cover y
    have := predecessor_stage_lt hy
    rw [x.property.1] at this
    exact this
  · exact p.source_initial y (Finset.mem_filter.mp hy).1

theorem mem_matchedNeighbors_iff (p : BoundedMatch A B) {n : ℕ}
    (x : p.New n) {y : Vertex compatible} (hy : p.Dom y) :
    y ∈ p.matchedNeighbors x.val ↔ Adj x.val y := by
  classical
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (adj_iff_predecessors _ _).mpr (Or.inr h)
    · exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_union.mpr
    rcases (adj_iff_predecessors _ _).mp h with h | h
    · right
      have hyA : y ∈ A := by
        by_contra hn
        obtain ⟨z, hz⟩ := hy
        exact x.property.2 (p.source_closed hz hn x.val h)
      exact Finset.mem_filter.mpr ⟨hyA, (adj_iff_predecessors _ _).mpr (Or.inl h)⟩
    · exact Or.inl h

noncomputable def targetStage (p : BoundedMatch A B) : ℕ := p.target_bound.choose

theorem lt_targetStage (p : BoundedMatch A B) {x y : Vertex compatible}
    (h : p.rel x y) : stage y < p.targetStage := p.target_bound.choose_spec h

noncomputable def imageParents (p : BoundedMatch A B) (x : Vertex compatible) :
    Finset (Vertex compatible) := by
  classical
  exact (p.matchedNeighbors x).image p.value

theorem imageParents_stage (p : BoundedMatch A B) (n : ℕ)
    (cover : ∀ x, stage x < n → p.Dom x) (x : p.New n)
    (y : Vertex compatible) (hy : y ∈ p.imageParents x.val) :
    stage y < p.targetStage := by
  classical
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  exact p.lt_targetStage (p.rel_value (p.matchedNeighbors_dom n cover x hz))

theorem imageParents_compatible (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    (x : p.New n) (y : Vertex compatible) (hy : y ∈ p.imageParents x.val) :
    compatible (color x.val) (color y) := by
  classical
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  have hd := p.matchedNeighbors_dom n cover x hz
  rw [← p.color_eq (p.rel_value hd)]
  exact compatible_of_adj hsymm ((p.mem_matchedNeighbors_iff x hd).mp hz)

/-- The exact fresh target: same color and copy tag, prescribed image parents. -/
noncomputable def newImage (hsymm : Symmetric compatible) (p : BoundedMatch A B)
    (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x) (x : p.New n) :
    Vertex compatible :=
  makeVertex p.targetStage (color x.val) (p.imageParents x.val) (rawTag x.val.val)
    (p.imageParents_stage n cover x) (imageParents_compatible hsymm p n cover x)

@[simp] theorem newImage_stage (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    (x : p.New n) : stage (newImage hsymm p n cover x) = p.targetStage := rfl

@[simp] theorem newImage_color (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    (x : p.New n) : color (newImage hsymm p n cover x) = color x.val := by
  simp only [newImage, color_makeVertex]

@[simp] theorem newImage_tag (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    (x : p.New n) : rawTag (newImage hsymm p n cover x).val = rawTag x.val.val := by
  simp only [newImage, makeVertex, rawTag_makeRaw]

@[simp] theorem newImage_predecessors (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    (x : p.New n) : predecessors (newImage hsymm p n cover x) = p.imageParents x.val :=
  predecessors_makeVertex ..

theorem newImage_not_ran (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    (x : p.New n) : ¬ p.Ran (newImage hsymm p n cover x) := by
  rintro ⟨y, hy⟩
  have h := p.lt_targetStage hy
  rw [newImage_stage] at h
  exact (Nat.lt_irrefl _) h

theorem mem_imageParents_iff (p : BoundedMatch A B) (n : ℕ)
    (cover : ∀ x, stage x < n → p.Dom x) (x : p.New n)
    {y z : Vertex compatible} (hy : p.rel y z) :
    z ∈ p.imageParents x.val ↔ Adj x.val y := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp h
    have hwy : w = y := p.left_unique
      (hwz ▸ p.rel_value (p.matchedNeighbors_dom n cover x hw)) hy
    subst w
    exact (p.mem_matchedNeighbors_iff x ⟨z, hy⟩).mp hw
  · intro h
    exact Finset.mem_image.mpr
      ⟨y, (p.mem_matchedNeighbors_iff x ⟨z, hy⟩).mpr h, p.value_eq hy⟩

theorem newImage_adj_old (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    (x : p.New n) {y z : Vertex compatible} (hy : p.rel y z) :
    Adj (newImage hsymm p n cover x) z ↔ Adj x.val y := by
  rw [adj_symm, adj_iff_predecessor_of_stage_lt]
  · rw [newImage_predecessors]
    exact p.mem_imageParents_iff n cover x hy
  · simpa only [newImage_stage] using p.lt_targetStage hy

theorem newImage_injective (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x) :
    Function.Injective (newImage hsymm p n cover) := by
  classical
  intro x y h
  have hc : color x.val = color y.val := by
    simpa only [newImage_color] using congrArg color h
  have hk : rawTag x.val.val = rawTag y.val.val := by
    simpa only [newImage_tag] using congrArg (fun z => rawTag z.val) h
  have hp : p.imageParents x.val = p.imageParents y.val := by
    simpa only [newImage_predecessors] using congrArg predecessors h
  have hn : p.matchedNeighbors x.val = p.matchedNeighbors y.val := by
    ext z
    constructor
    · intro hz
      have him : p.value z ∈ p.imageParents x.val := Finset.mem_image.mpr ⟨z, hz, rfl⟩
      rw [hp] at him
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp him
      have hwz : w = z := p.value_injective
        (p.matchedNeighbors_dom n cover y hw) (p.matchedNeighbors_dom n cover x hz) heq
      exact hwz ▸ hw
    · intro hz
      have him : p.value z ∈ p.imageParents y.val := Finset.mem_image.mpr ⟨z, hz, rfl⟩
      rw [← hp] at him
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp him
      have hwz : w = z := p.value_injective
        (p.matchedNeighbors_dom n cover x hw) (p.matchedNeighbors_dom n cover y hz) heq
      exact hwz ▸ hw
  have hpred : predecessors x.val = predecessors y.val := by
    ext z
    have hboth (a b : p.New n) (hab : p.matchedNeighbors a.val = p.matchedNeighbors b.val)
        (hz : z ∈ predecessors a.val) : z ∈ predecessors b.val := by
      have hza : stage z < n := by simpa only [a.property.1] using predecessor_stage_lt hz
      have hzd := cover z hza
      have hznb : z ∈ p.matchedNeighbors b.val := by
        rw [← hab]
        exact Finset.mem_union.mpr (Or.inl hz)
      have haz := (p.mem_matchedNeighbors_iff b hzd).mp hznb
      exact (adj_iff_predecessor_of_stage_lt (by simpa only [b.property.1] using hza)).mp
        ((adj_symm _ _).mp haz)
    exact ⟨hboth x y hn, hboth y x hn.symm⟩
  apply Subtype.ext
  exact vertex_ext (x.property.1.trans y.property.1.symm) hc hpred hk

/-- Old matches together with the explicit simultaneous placement. -/
def stepRel (hsymm : Symmetric compatible) (p : BoundedMatch A B)
    (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    (x y : Vertex compatible) : Prop :=
  p.rel x y ∨ ∃ a : p.New n, a.val = x ∧ newImage hsymm p n cover a = y

theorem stepRel_right_unique (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    {x y z : Vertex compatible}
    (hxy : stepRel hsymm p n cover x y) (hxz : stepRel hsymm p n cover x z) : y = z := by
  rcases hxy with hxy | ⟨a, ha, hay⟩
  · rcases hxz with hxz | ⟨b, hb, hbz⟩
    · exact p.right_unique hxy hxz
    · exfalso
      apply b.property.2
      rw [hb]
      exact ⟨y, hxy⟩
  · rcases hxz with hxz | ⟨b, hb, hbz⟩
    · exfalso
      apply a.property.2
      rw [ha]
      exact ⟨z, hxz⟩
    · have hab : a = b := Subtype.ext (ha.trans hb.symm)
      exact hay.symm.trans ((congrArg (newImage hsymm p n cover) hab).trans hbz)

theorem stepRel_left_unique (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    {x y z : Vertex compatible}
    (hxz : stepRel hsymm p n cover x z) (hyz : stepRel hsymm p n cover y z) : x = y := by
  rcases hxz with hxz | ⟨a, ha, haz⟩
  · rcases hyz with hyz | ⟨b, hb, hbz⟩
    · exact p.left_unique hxz hyz
    · exfalso
      apply newImage_not_ran hsymm p n cover b
      rw [hbz]
      exact ⟨x, hxz⟩
  · rcases hyz with hyz | ⟨b, hb, hbz⟩
    · exfalso
      apply newImage_not_ran hsymm p n cover a
      rw [haz]
      exact ⟨y, hyz⟩
    · have hab : a = b := newImage_injective hsymm p n cover (haz.trans hbz.symm)
      exact ha.symm.trans ((congrArg Subtype.val hab).trans hb)

theorem stepRel_color (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    {x y : Vertex compatible} (hxy : stepRel hsymm p n cover x y) :
    color x = color y := by
  rcases hxy with hxy | ⟨a, rfl, rfl⟩
  · exact p.color_eq hxy
  · exact (newImage_color hsymm p n cover a).symm

theorem stepRel_adj (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    {x y x' y' : Vertex compatible}
    (hxy : stepRel hsymm p n cover x y) (hxy' : stepRel hsymm p n cover x' y') :
    Adj x x' ↔ Adj y y' := by
  rcases hxy with hxy | ⟨a, rfl, rfl⟩
  · rcases hxy' with hxy' | ⟨b, rfl, rfl⟩
    · exact p.adj_iff hxy hxy'
    · exact (adj_symm _ _).trans
        ((newImage_adj_old hsymm p n cover b hxy).symm.trans (adj_symm _ _))
  · rcases hxy' with hxy' | ⟨b, rfl, rfl⟩
    · exact (newImage_adj_old hsymm p n cover a hxy').symm
    · exact iff_of_false
        (not_adj_of_same_stage (a.property.1.trans b.property.1.symm))
        (not_adj_of_same_stage ((newImage_stage hsymm p n cover a).trans
          (newImage_stage hsymm p n cover b).symm))

/-- A concrete extension that matches the entire source stage `n`. -/
noncomputable def extendStage (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x) :
    BoundedMatch A B where
  rel := stepRel hsymm p n cover
  right_unique := stepRel_right_unique hsymm p n cover
  left_unique := stepRel_left_unique hsymm p n cover
  color_eq := stepRel_color hsymm p n cover
  adj_iff := stepRel_adj hsymm p n cover
  source_bound := by
    obtain ⟨m, hm⟩ := p.source_bound
    refine ⟨max m (n + 1), ?_⟩
    intro x y h
    rcases h with h | ⟨a, rfl, rfl⟩
    · exact lt_of_lt_of_le (hm h) (le_max_left _ _)
    · exact lt_of_lt_of_le
        (by rw [a.property.1]; exact Nat.lt_succ_self n) (le_max_right _ _)
  target_bound := by
    refine ⟨p.targetStage + 1, ?_⟩
    intro x y h
    rcases h with h | ⟨a, rfl, rfl⟩
    · exact Nat.lt_succ_of_lt (p.lt_targetStage h)
    · simp only [newImage_stage, Nat.lt_succ_self]
  source_initial := by
    intro x hx
    obtain ⟨y, hy⟩ := p.source_initial x hx
    exact ⟨y, Or.inl hy⟩
  target_initial := by
    intro y hy
    obtain ⟨x, hx⟩ := p.target_initial y hy
    exact ⟨x, Or.inl hx⟩
  source_closed := by
    intro x y h hx w hw
    rcases h with h | ⟨a, rfl, rfl⟩
    · obtain ⟨z, hz⟩ := p.source_closed h hx w hw
      exact ⟨z, Or.inl hz⟩
    · have hstage : stage w < n := by
        simpa only [a.property.1] using predecessor_stage_lt hw
      obtain ⟨z, hz⟩ := cover w hstage
      exact ⟨z, Or.inl hz⟩
  target_closed := by
    classical
    intro x y h hy w hw
    rcases h with h | ⟨a, rfl, rfl⟩
    · obtain ⟨z, hz⟩ := p.target_closed h hy w hw
      exact ⟨z, Or.inl hz⟩
    · rw [newImage_predecessors] at hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨z, Or.inl (p.rel_value (p.matchedNeighbors_dom n cover a hz))⟩

theorem extendStage_extends (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x) :
    (extendStage hsymm p n cover).Extends p := by
  intro x y h
  exact Or.inl h

theorem extendStage_covers (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x)
    (x : Vertex compatible) (hx : stage x ≤ n) :
    (extendStage hsymm p n cover).Dom x := by
  classical
  by_cases hd : p.Dom x
  · exact dom_mono (extendStage_extends hsymm p n cover) hd
  · have hs : stage x = n := by
      by_contra hn
      exact hd (cover x (by omega))
    let a : p.New n := ⟨x, hs, hd⟩
    exact ⟨newImage hsymm p n cover a, Or.inr ⟨a, rfl, rfl⟩⟩

/-- The extension theorem used in the alternating construction. It is proved
from the concrete vertices; it is not a homogeneity premise. -/
theorem extend_source (hsymm : Symmetric compatible)
    (p : BoundedMatch A B) (n : ℕ) (cover : ∀ x, stage x < n → p.Dom x) :
    ∃ q : BoundedMatch A B, q.Extends p ∧ ∀ x, stage x ≤ n → q.Dom x :=
  ⟨extendStage hsymm p n cover, extendStage_extends hsymm p n cover,
    extendStage_covers hsymm p n cover⟩

end Boffa.StagedGraph.BoundedMatch
