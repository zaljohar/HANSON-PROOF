import Boffa.StagedGraph
import Boffa.GraphMaps

/-!
# Whole-stage extension for the concrete colored graph

The construction keeps the domain and range bounded in construction stage.
Apart from an initial finite exceptional set on each side, the matched sets
are closed under designated earlier neighbors. This allows an entire stage,
with arbitrarily many colors, to be handled in a single extension.
-/

namespace Boffa.StagedGraph

universe u v
variable {Color : Type u} {compatible : Color → Color → Prop}

/-- The designated earlier neighbors, now as valid graph vertices. -/
noncomputable def predecessors (x : Vertex compatible) : Finset (Vertex compatible) := by
  classical
  exact (earlierNeighbors x.val).attach.map
    ⟨(fun w => ⟨w.val, ((validRaw_iff compatible x.val).mp x.property w.val w.property).2⟩),
      by
        intro a b h
        apply Subtype.ext
        exact congrArg (fun z : Vertex compatible => z.val) h⟩

theorem mem_predecessors (x y : Vertex compatible) :
    y ∈ predecessors x ↔ y.val ∈ earlierNeighbors x.val := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp h
    have hraw : w.val = y.val := congrArg Subtype.val heq
    exact hraw ▸ w.property
  · intro h
    apply Finset.mem_map.mpr
    exact ⟨⟨y.val, h⟩, Finset.mem_attach _ _, rfl⟩

theorem predecessor_stage_lt {x y : Vertex compatible} (h : y ∈ predecessors x) :
    stage y < stage x := stage_lt_of_mem_earlierNeighbors ((mem_predecessors x y).mp h)

theorem adj_iff_predecessors (x y : Vertex compatible) :
    Adj x y ↔ x ∈ predecessors y ∨ y ∈ predecessors x := by
  rw [mem_predecessors, mem_predecessors]
  rfl

theorem not_adj_of_same_stage {x y : Vertex compatible} (h : stage x = stage y) :
    ¬ Adj x y := by
  rw [adj_iff_predecessors]
  rintro (ha | ha)
  · have := predecessor_stage_lt ha
    omega
  · have := predecessor_stage_lt ha
    omega

theorem adj_iff_predecessor_of_stage_lt {x y : Vertex compatible}
    (h : stage x < stage y) : Adj x y ↔ x ∈ predecessors y := by
  rw [adj_iff_predecessors]
  constructor
  · rintro (ha | ha)
    · exact ha
    · have := predecessor_stage_lt ha
      omega
  · exact Or.inl

theorem rawVertex_ext {x y : RawVertex Color} (hs : x.1 = y.1)
    (hc : rawColor x = rawColor y) (hp : earlierNeighbors x = earlierNeighbors y)
    (hk : rawTag x = rawTag y) : x = y := by
  rcases x with ⟨n, a⟩
  rcases y with ⟨m, b⟩
  dsimp at hs
  subst m
  have hview : stageView n a = stageView n b := by
    apply Prod.ext hc
    apply Prod.ext _ hk
    exact Finset.map_injective (earlierEmbedding n) hp
  have hab : a = b := (stageView n).injective hview
  subst b
  rfl

theorem rawNeighbors_eq_image_predecessors (x : Vertex compatible) :
    earlierNeighbors x.val = (predecessors x).map
      ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical
  ext w
  constructor
  · intro hw
    let y : Vertex compatible :=
      ⟨w, ((validRaw_iff compatible x.val).mp x.property w hw).2⟩
    exact Finset.mem_map.mpr ⟨y, (mem_predecessors x y).mpr hw, rfl⟩
  · intro hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
    exact (mem_predecessors x y).mp hy

theorem vertex_ext {x y : Vertex compatible} (hs : stage x = stage y)
    (hc : color x = color y) (hp : predecessors x = predecessors y)
    (hk : rawTag x.val = rawTag y.val) : x = y := by
  classical
  apply Subtype.ext
  apply rawVertex_ext hs hc _ hk
  rw [rawNeighbors_eq_image_predecessors, rawNeighbors_eq_image_predecessors, hp]

theorem predecessors_makeVertex (n : ℕ) (c : Color) (F : Finset (Vertex compatible))
    (k : ℕ) (hstage : ∀ x ∈ F, stage x < n)
    (hcompatible : ∀ x ∈ F, compatible c (color x)) :
    predecessors (makeVertex n c F k hstage hcompatible) = F := by
  ext x
  rw [mem_predecessors]
  exact earlierNeighbor_makeVertex_iff n c F k hstage hcompatible x

/-- A bounded partial color-preserving graph bijection. The exceptional finite
sets `A,B` are the original tuple ranges; matched vertices outside them have
all their earlier neighbors matched. -/
structure BoundedMatch (A B : Finset (Vertex compatible)) where
  rel : Vertex compatible → Vertex compatible → Prop
  right_unique : ∀ {x y z}, rel x y → rel x z → y = z
  left_unique : ∀ {x y z}, rel x z → rel y z → x = y
  color_eq : ∀ {x y}, rel x y → color x = color y
  adj_iff : ∀ {x y x' y'}, rel x y → rel x' y' → (Adj x x' ↔ Adj y y')
  source_bound : ∃ n : ℕ, ∀ {x y}, rel x y → stage x < n
  target_bound : ∃ n : ℕ, ∀ {x y}, rel x y → stage y < n
  source_initial : ∀ x ∈ A, ∃ y, rel x y
  target_initial : ∀ y ∈ B, ∃ x, rel x y
  source_closed : ∀ {x y}, rel x y → x ∉ A → ∀ w ∈ predecessors x, ∃ z, rel w z
  target_closed : ∀ {x y}, rel x y → y ∉ B → ∀ w ∈ predecessors y, ∃ z, rel z w

namespace BoundedMatch

variable {A B : Finset (Vertex compatible)}

def Dom (p : BoundedMatch A B) (x : Vertex compatible) : Prop := ∃ y, p.rel x y
def Ran (p : BoundedMatch A B) (y : Vertex compatible) : Prop := ∃ x, p.rel x y

def Extends (q p : BoundedMatch A B) : Prop := ∀ ⦃x y⦄, p.rel x y → q.rel x y

def symm (p : BoundedMatch A B) : BoundedMatch B A where
  rel := fun x y => p.rel y x
  right_unique := fun h₁ h₂ => p.left_unique h₁ h₂
  left_unique := fun h₁ h₂ => p.right_unique h₁ h₂
  color_eq := fun h => (p.color_eq h).symm
  adj_iff := fun h₁ h₂ => (p.adj_iff h₁ h₂).symm
  source_bound := by
    obtain ⟨n, hn⟩ := p.target_bound
    exact ⟨n, fun h => hn h⟩
  target_bound := by
    obtain ⟨n, hn⟩ := p.source_bound
    exact ⟨n, fun h => hn h⟩
  source_initial := p.target_initial
  target_initial := p.source_initial
  source_closed := p.target_closed
  target_closed := p.source_closed

/-- A total representative of the partial map; outside its domain use identity. -/
noncomputable def value (p : BoundedMatch A B) (x : Vertex compatible) : Vertex compatible := by
  classical
  exact if h : p.Dom x then h.choose else x

theorem rel_value (p : BoundedMatch A B) {x : Vertex compatible} (hx : p.Dom x) :
    p.rel x (p.value x) := by
  simpa [value, dif_pos hx] using hx.choose_spec

theorem value_eq (p : BoundedMatch A B) {x y : Vertex compatible} (h : p.rel x y) :
    p.value x = y := p.right_unique (p.rel_value ⟨y, h⟩) h

theorem value_injective (p : BoundedMatch A B) {x y : Vertex compatible}
    (hx : p.Dom x) (hy : p.Dom y) (h : p.value x = p.value y) : x = y := by
  apply p.left_unique (p.rel_value hx)
  simpa [h] using p.rel_value hy

theorem dom_mono {p q : BoundedMatch A B} (h : q.Extends p) {x : Vertex compatible}
    (hx : p.Dom x) : q.Dom x := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, h hy⟩

theorem ran_mono {p q : BoundedMatch A B} (h : q.Extends p) {x : Vertex compatible}
    (hx : p.Ran x) : q.Ran x := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, h hy⟩

end BoundedMatch
end Boffa.StagedGraph
