import Mathlib.Data.Finset.Lattice.Fold
import Boffa.VariableEncoding

/-!
# Concrete finite-stage colored graph

This is the manuscript's graph construction with arbitrary color type `Color`.
A raw stage-`n` vertex is exactly a color, a finite set of raw earlier vertices,
and a natural-number copy tag. The outer sigma type supplies its stage `n`.
Validity requires every designated earlier neighbor to be valid and have a
compatible color. Edges are exactly designated earlier-neighbor incidences.

The recursive types are unfolded through a cast equivalence; no graph-existence
or finite-pattern-realization field is postulated. All finiteness in this module
is ordinary Lean finiteness. Interpretation in a nonstandard ground model is a
separate obligation, as is the full stagewise homogeneity argument.
-/

namespace Boffa.StagedGraph

universe u

/-- All raw vertices at a specified finite construction stage. -/
def RawStage (Color : Type u) : (n : ℕ) → Type u
  | n => Color × Finset (Σ i : Fin n, RawStage Color i.val) × ℕ
termination_by n => n

/-- The explicit unfolding equivalence for the recursively defined stage. -/
def stageView {Color : Type u} (n : ℕ) :
    RawStage Color n ≃ (Color × Finset (Σ i : Fin n, RawStage Color i.val) × ℕ) :=
  Equiv.cast (RawStage.eq_def Color n)

/-- Raw vertices across all finite stages. -/
abbrev RawVertex (Color : Type u) := Σ n : ℕ, RawStage Color n

/-- Raw vertices whose stage is strictly below `n`. -/
abbrev Earlier (Color : Type u) (n : ℕ) := Σ i : Fin n, RawStage Color i.val

def forgetEarlier {Color : Type u} (n : ℕ) : Earlier Color n → RawVertex Color :=
  fun v => ⟨v.1.val, v.2⟩

theorem forgetEarlier_injective {Color : Type u} (n : ℕ) :
    Function.Injective (forgetEarlier (Color := Color) n) := by
  rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
  cases h
  rfl

def earlierEmbedding {Color : Type u} (n : ℕ) :
    Earlier Color n ↪ RawVertex Color :=
  ⟨forgetEarlier n, forgetEarlier_injective n⟩

def rawColor {Color : Type u} (v : RawVertex Color) : Color :=
  (stageView v.1 v.2).1

def rawTag {Color : Type u} (v : RawVertex Color) : ℕ :=
  (stageView v.1 v.2).2.2

def rawParents {Color : Type u} (v : RawVertex Color) : Finset (Earlier Color v.1) :=
  (stageView v.1 v.2).2.1

def earlierNeighbors {Color : Type u} (v : RawVertex Color) : Finset (RawVertex Color) :=
  (rawParents v).map (earlierEmbedding v.1)

theorem stage_lt_of_mem_earlierNeighbors {Color : Type u} {v w : RawVertex Color}
    (h : w ∈ earlierNeighbors v) : w.1 < v.1 := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
  exact a.1.isLt

/-- The actual raw constructor, with all its stage data supplied. -/
def makeRaw {Color : Type u} (n : ℕ) (c : Color) (F : Finset (Earlier Color n))
    (k : ℕ) : RawVertex Color :=
  ⟨n, (stageView n).symm (c, F, k)⟩

@[simp] theorem stage_makeRaw {Color : Type u} (n : ℕ) (c : Color)
    (F : Finset (Earlier Color n)) (k : ℕ) : (makeRaw n c F k).1 = n := rfl

@[simp] theorem rawColor_makeRaw {Color : Type u} (n : ℕ) (c : Color)
    (F : Finset (Earlier Color n)) (k : ℕ) : rawColor (makeRaw n c F k) = c := by
  exact congrArg Prod.fst ((stageView (Color := Color) n).apply_symm_apply (c, F, k))

@[simp] theorem rawTag_makeRaw {Color : Type u} (n : ℕ) (c : Color)
    (F : Finset (Earlier Color n)) (k : ℕ) : rawTag (makeRaw n c F k) = k := by
  exact congrArg (fun t => t.2.2) ((stageView (Color := Color) n).apply_symm_apply (c, F, k))

@[simp] theorem earlierNeighbors_makeRaw {Color : Type u} (n : ℕ) (c : Color)
    (F : Finset (Earlier Color n)) (k : ℕ) :
    earlierNeighbors (makeRaw n c F k) = F.map (earlierEmbedding n) := by
  exact congrArg (fun t => t.2.1.map (earlierEmbedding n))
    ((stageView (Color := Color) n).apply_symm_apply (c, F, k))

theorem makeRaw_tag_injective {Color : Type u} (n : ℕ) (c : Color)
    (F : Finset (Earlier Color n)) : Function.Injective (makeRaw n c F) := by
  intro k l h
  simpa using congrArg rawTag h

/-- All designated earlier neighbors must themselves be valid and compatible. -/
def ValidRaw {Color : Type u} (compatible : Color → Color → Prop) : RawVertex Color → Prop
  | v => ∀ w ∈ earlierNeighbors v, compatible (rawColor v) (rawColor w) ∧ ValidRaw compatible w
termination_by v => v.1
decreasing_by exact stage_lt_of_mem_earlierNeighbors ‹_›

theorem validRaw_iff {Color : Type u} (compatible : Color → Color → Prop)
    (v : RawVertex Color) :
    ValidRaw compatible v ↔
      ∀ w ∈ earlierNeighbors v, compatible (rawColor v) (rawColor w) ∧ ValidRaw compatible w := by
  rw [ValidRaw]

theorem valid_makeRaw {Color : Type u} (compatible : Color → Color → Prop)
    (n : ℕ) (c : Color) (F : Finset (Earlier Color n)) (k : ℕ)
    (hF : ∀ a ∈ F, compatible c (rawColor (forgetEarlier n a)) ∧
      ValidRaw compatible (forgetEarlier n a)) :
    ValidRaw compatible (makeRaw n c F k) := by
  rw [validRaw_iff]
  intro w hw
  rw [earlierNeighbors_makeRaw] at hw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
  simpa [earlierEmbedding] using hF a ha

/-- The concrete graph vertices, restricted to valid stage data. -/
abbrev Vertex {Color : Type u} (compatible : Color → Color → Prop) :=
  {v : RawVertex Color // ValidRaw compatible v}

def stage {Color : Type u} {compatible : Color → Color → Prop}
    (v : Vertex compatible) : ℕ := v.val.1

def color {Color : Type u} {compatible : Color → Color → Prop}
    (v : Vertex compatible) : Color := rawColor v.val

def Adj {Color : Type u} {compatible : Color → Color → Prop}
    (v w : Vertex compatible) : Prop :=
  v.val ∈ earlierNeighbors w.val ∨ w.val ∈ earlierNeighbors v.val

theorem adj_symm {Color : Type u} {compatible : Color → Color → Prop}
    (v w : Vertex compatible) : Adj v w ↔ Adj w v := or_comm

theorem adj_irrefl {Color : Type u} {compatible : Color → Color → Prop}
    (v : Vertex compatible) : ¬ Adj v v := by
  rintro (h | h) <;> exact (Nat.lt_irrefl _) (stage_lt_of_mem_earlierNeighbors h)

theorem compatible_of_adj {Color : Type u} {compatible : Color → Color → Prop}
    (hsymm : Symmetric compatible) {v w : Vertex compatible} (h : Adj v w) :
    compatible (color v) (color w) := by
  rcases h with h | h
  · exact hsymm ((validRaw_iff compatible w.val).mp w.property v.val h).1
  · exact ((validRaw_iff compatible v.val).mp v.property w.val h).1

/-- Repackage a finite set of already constructed vertices as earlier-stage data. -/
noncomputable def liftParents {Color : Type u} {compatible : Color → Color → Prop}
    (n : ℕ) (F : Finset (Vertex compatible)) (hstage : ∀ v ∈ F, stage v < n) :
    Finset (Earlier Color n) := by
  classical
  exact F.attach.image fun v => ⟨⟨stage v.val, hstage v.val v.property⟩, v.val.val.2⟩

theorem mem_map_liftParents_iff {Color : Type u} {compatible : Color → Color → Prop}
    (n : ℕ) (F : Finset (Vertex compatible)) (hstage : ∀ v ∈ F, stage v < n)
    (w : RawVertex Color) :
    w ∈ (liftParents n F hstage).map (earlierEmbedding n) ↔
      ∃ v ∈ F, v.val = w := by
  classical
  constructor
  · intro hw
    obtain ⟨a, ha, haw⟩ := Finset.mem_map.mp hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨v.val, v.property, haw⟩
  · rintro ⟨v, hv, rfl⟩
    apply Finset.mem_map.mpr
    refine ⟨⟨⟨stage v, hstage v hv⟩, v.val.2⟩, ?_, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩

/-- Construct an actual vertex with the specified color and earlier neighbors. -/
noncomputable def makeVertex {Color : Type u} {compatible : Color → Color → Prop}
    (n : ℕ) (c : Color) (F : Finset (Vertex compatible)) (k : ℕ)
    (hstage : ∀ v ∈ F, stage v < n)
    (hcompatible : ∀ v ∈ F, compatible c (color v)) : Vertex compatible :=
  ⟨makeRaw n c (liftParents n F hstage) k, by
    rw [validRaw_iff]
    intro w hw
    rw [earlierNeighbors_makeRaw] at hw
    obtain ⟨v, hv, rfl⟩ := (mem_map_liftParents_iff n F hstage w).mp hw
    exact ⟨by simpa [color] using hcompatible v hv, v.property⟩⟩

@[simp] theorem stage_makeVertex {Color : Type u} {compatible : Color → Color → Prop}
    (n : ℕ) (c : Color) (F : Finset (Vertex compatible)) (k : ℕ)
    (hstage : ∀ v ∈ F, stage v < n)
    (hcompatible : ∀ v ∈ F, compatible c (color v)) :
    stage (makeVertex n c F k hstage hcompatible) = n := rfl

@[simp] theorem color_makeVertex {Color : Type u} {compatible : Color → Color → Prop}
    (n : ℕ) (c : Color) (F : Finset (Vertex compatible)) (k : ℕ)
    (hstage : ∀ v ∈ F, stage v < n)
    (hcompatible : ∀ v ∈ F, compatible c (color v)) :
    color (makeVertex n c F k hstage hcompatible) = c := by
  simp [color, makeVertex]

theorem earlierNeighbor_makeVertex_iff {Color : Type u} {compatible : Color → Color → Prop}
    (n : ℕ) (c : Color) (F : Finset (Vertex compatible)) (k : ℕ)
    (hstage : ∀ v ∈ F, stage v < n)
    (hcompatible : ∀ v ∈ F, compatible c (color v)) (v : Vertex compatible) :
    v.val ∈ earlierNeighbors (makeVertex n c F k hstage hcompatible).val ↔ v ∈ F := by
  change v.val ∈ earlierNeighbors (makeRaw n c (liftParents n F hstage) k) ↔ v ∈ F
  rw [earlierNeighbors_makeRaw, mem_map_liftParents_iff]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hwv : w = v := Subtype.ext heq
    simpa [hwv] using hw
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- Among all earlier vertices, adjacency to a constructed vertex is precisely
membership in its chosen finite neighbor set. -/
theorem adj_makeVertex_iff_of_stage_lt {Color : Type u} {compatible : Color → Color → Prop}
    (n : ℕ) (c : Color) (F : Finset (Vertex compatible)) (k : ℕ)
    (hstage : ∀ v ∈ F, stage v < n)
    (hcompatible : ∀ v ∈ F, compatible c (color v))
    (v : Vertex compatible) (hv : stage v < n) :
    Adj v (makeVertex n c F k hstage hcompatible) ↔ v ∈ F := by
  constructor
  · rintro (h | h)
    · exact (earlierNeighbor_makeVertex_iff n c F k hstage hcompatible v).mp h
    · have hlt : n < stage v := stage_lt_of_mem_earlierNeighbors h
      omega
  · intro h
    exact Or.inl ((earlierNeighbor_makeVertex_iff n c F k hstage hcompatible v).mpr h)

/-- Distinct natural tags give distinct copies with the same remaining data. -/
theorem makeVertex_tag_injective {Color : Type u} {compatible : Color → Color → Prop}
    (n : ℕ) (c : Color) (F : Finset (Vertex compatible))
    (hstage : ∀ v ∈ F, stage v < n)
    (hcompatible : ∀ v ∈ F, compatible c (color v)) :
    Function.Injective (fun k => makeVertex n c F k hstage hcompatible) := by
  intro k l h
  apply makeRaw_tag_injective n c (liftParents n F hstage)
  exact congrArg Subtype.val h

/-- Every finite set of vertices is bounded by a natural construction stage. -/
theorem exists_stage_above {Color : Type u} {compatible : Color → Color → Prop}
    (S : Finset (Vertex compatible)) : ∃ n : ℕ, ∀ v ∈ S, stage v < n := by
  refine ⟨S.sup stage + 1, ?_⟩
  intro v hv
  exact Nat.lt_succ_of_le (Finset.le_sup hv)

/-- Every compatible finite adjacency pattern is realized at a later stage.
`F` is the desired neighbor set and `S` is the finite set on which the entire
pattern, both positive and negative, is prescribed. -/
theorem realize_finite_pattern {Color : Type u} {compatible : Color → Color → Prop}
    (S F : Finset (Vertex compatible)) (hFS : F ⊆ S) (c : Color)
    (hcompatible : ∀ v ∈ F, compatible c (color v)) :
    ∃ z : Vertex compatible,
      color z = c ∧ (∀ v ∈ S, stage v < stage z) ∧
        ∀ v ∈ S, (Adj v z ↔ v ∈ F) := by
  obtain ⟨n, hn⟩ := exists_stage_above S
  have hFstage : ∀ v ∈ F, stage v < n := fun v hv => hn v (hFS hv)
  refine ⟨makeVertex n c F 0 hFstage hcompatible, color_makeVertex .., ?_, ?_⟩
  · exact hn
  · intro v hv
    exact adj_makeVertex_iff_of_stage_lt n c F 0 hFstage hcompatible v (hn v hv)

/-- A permitted color actually produces a neighbor, by the singleton pattern. -/
theorem exists_neighbor_of_color {Color : Type u} {compatible : Color → Color → Prop}
    (c : Color) (v : Vertex compatible) (hcompatible : compatible c (color v)) :
    ∃ z : Vertex compatible, color z = c ∧ Adj z v := by
  classical
  have hcomp : ∀ w ∈ ({v} : Finset (Vertex compatible)), compatible c (color w) := by
    intro w hw
    have hwv : w = v := Finset.mem_singleton.mp hw
    simpa [hwv] using hcompatible
  obtain ⟨z, hzcolor, hzstage, hzpattern⟩ :=
    realize_finite_pattern {v} {v} (fun _ h => h) c hcomp
  have hvz : Adj v z := (hzpattern v (by simp)).mpr (by simp)
  exact ⟨z, hzcolor, (adj_symm z v).mpr hvz⟩

/-- A later vertex of any color compatible with `v` can distinguish `v` from
any other vertex `w`. Compatibility with the negative vertex is unnecessary. -/
theorem exists_distinguishing_neighbor_of_color
    {Color : Type u} {compatible : Color → Color → Prop}
    (c : Color) (v w : Vertex compatible) (hne : v ≠ w)
    (hcompatible : compatible c (color v)) :
    ∃ z : Vertex compatible, color z = c ∧ Adj z v ∧ ¬ Adj z w := by
  classical
  have hcomp : ∀ a ∈ ({v} : Finset (Vertex compatible)), compatible c (color a) := by
    intro a ha
    have hav : a = v := Finset.mem_singleton.mp ha
    simpa [hav] using hcompatible
  have hsub : ({v} : Finset (Vertex compatible)) ⊆ {v, w} := by simp
  obtain ⟨z, hzcolor, hzstage, hzpattern⟩ :=
    realize_finite_pattern {v, w} {v} hsub c hcomp
  have hvz : Adj v z := (hzpattern v (by simp)).mpr (by simp)
  have hwz : ¬ Adj w z := by
    intro h
    have hwv : w = v := Finset.mem_singleton.mp ((hzpattern w (by simp)).mp h)
    exact hne hwv.symm
  exact ⟨z, hzcolor, (adj_symm z v).mpr hvz, fun h => hwz ((adj_symm z w).mp h)⟩

/-- A region of the concrete graph selected solely by its colors. -/
abbrev Region {Color : Type u} (compatible : Color → Color → Prop)
    (predicate : Color → Prop) := {v : Vertex compatible // predicate (color v)}

def regionAdj {Color : Type u} {compatible : Color → Color → Prop}
    (input target : Color → Prop) (x : Region compatible input)
    (v : Region compatible target) : Prop := Adj x.val v.val

/-- Color availability implies actual nonempty neighborhoods in the input region. -/
theorem region_neighbor_nonempty {Color : Type u} {compatible : Color → Color → Prop}
    (input target : Color → Prop)
    (hcolors : ∀ c, target c → ∃ d, input d ∧ compatible d c)
    (v : Region compatible target) :
    ∃ x : Region compatible input, regionAdj input target x v := by
  obtain ⟨c, hc, hcomp⟩ := hcolors (color v.val) v.property
  obtain ⟨z, hzcolor, hzv⟩ := exists_neighbor_of_color c v.val hcomp
  refine ⟨⟨z, ?_⟩, hzv⟩
  simpa [hzcolor] using hc

/-- The finite-pattern construction supplies the distinguishing-neighbor
property, so this graph hypothesis no longer has to be postulated. -/
theorem region_neighborhood_separating
    {Color : Type u} {compatible : Color → Color → Prop}
    (input target : Color → Prop)
    (hcolors : ∀ c, target c → ∃ d, input d ∧ compatible d c) :
    Boffa.NeighborhoodSeparating (regionAdj (compatible := compatible) input target) := by
  intro v w hvw
  obtain ⟨c, hc, hcomp⟩ := hcolors (color v.val) v.property
  have hval : v.val ≠ w.val := fun h => hvw (Subtype.ext h)
  obtain ⟨z, hzcolor, hzv, hzw⟩ :=
    exists_distinguishing_neighbor_of_color c v.val w.val hval hcomp
  have hzinput : input (color z) := by simpa [hzcolor] using hc
  refine ⟨⟨z, hzinput⟩, ?_⟩
  intro heq
  change Adj z v.val = Adj z w.val at heq
  exact hzw (Eq.mp heq hzv)

/-- The literal neighborhood-list encoding is injective for the graph actually
constructed here. The remaining premise concerns only available compatible
colors, not graph existence, graph homogeneity, or neighborhood separation. -/
theorem region_encoding_injective
    {Color : Type u} {compatible : Color → Color → Prop}
    (input target : Color → Prop)
    (hcolors : ∀ c, target c → ∃ d, input d ∧ compatible d c) :
    Function.Injective
      (Boffa.encodeNeighborhoodList (regionAdj (compatible := compatible) input target)) := by
  apply Boffa.encodeNeighborhoodList_injective_of_separating
  · exact region_neighbor_nonempty input target hcolors
  · exact region_neighborhood_separating input target hcolors

end Boffa.StagedGraph
