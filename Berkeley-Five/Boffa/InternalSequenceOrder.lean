import Boffa.SequenceTail
import Boffa.InternalRelationOperations

/-! Internal comparisons of the increasing sequences indexing the graph.
All indices and values range over the model's own omega. -/
namespace Boffa.InternalSequenceOrder

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOmega InternalOrdinals
  SequenceCompactness

universe u
variable {M : Type u} {E : M → M → Prop}

def Le (E : M → M → Prop) (x y : M) : Prop := x = y ∨ E x y

theorem le_trans (h₁ : Le E x y) (h₂ : Le E y z)
    (hz : IsOrdinal E z) : Le E x z := by
  rcases h₁ with rfl|hxy
  · exact h₂
  · rcases h₂ with rfl|hyz
    · exact Or.inr hxy
    · exact Or.inr (hz.1 _ hyz _ hxy)

theorem lt_le (hz : IsOrdinal E z) (h₁ : E x y) (h₂ : Le E y z) : E x z := by
  rcases h₂ with rfl|hyz
  · exact h₁
  · exact hz.1 _ hyz _ h₁

theorem le_lt (hz : IsOrdinal E z) (h₁ : Le E x y) (h₂ : E y z) : E x z := by
  rcases h₁ with rfl|hxy
  · exact h₂
  · exact hz.1 _ h₂ _ hxy

def leAt {n} (x y : Fin n) : Formula n :=
  (Formula.equal x y).or (.member x y)

@[simp] theorem realize_leAt {n} (x y : Fin n) (a : Fin n → M) :
    Realize E (leAt x y) a ↔ Le E (a x) (a y) := by
  rw [leAt,realize_or]
  rfl

def PointwiseLE (E : M → M → Prop) (u v : M) : Prop :=
  ∀ i x y, Rel E u i x → Rel E v i y → Le E x y

def pointwiseFormula : Formula 2 :=
  .all (.all (.all (.implies (relAt 3 2 1) (.implies (relAt 4 2 0) (leAt 1 0)))))

theorem realize_pointwise (a : Fin 2 → M) :
    Realize E pointwiseFormula a ↔ PointwiseLE E (a 0) (a 1) := by
  simp only [pointwiseFormula,Realize,realize_relAt,realize_leAt]
  rfl

variable (hz : ZFModel E)
local notation "w" => omega hz

def Tail (E : M → M → Prop) (hz : ZFModel E) (u t : M) : Prop :=
  ∀ i y, E i (omega hz) → (Rel E t i y ↔ Rel E u (succ hz i) y)

def tailValue : Formula 3 :=
  ((successorAt 0 1).and (relAt 3 0 2)).exists_

theorem tailValue_spec (u i y : M) :
    Realize E tailValue (extend i (extend y (fun _ : Fin 1 => u))) ↔
      Rel E u (succ hz i) y := by
  simp only [tailValue,realize_exists,realize_and,realize_successorAt,realize_relAt,isSuccessor_iff hz]
  change (∃ k, k = succ hz i ∧ Rel E u k y) ↔ Rel E u (succ hz i) y
  exact exists_eq_left

theorem exists_tail {u : M} (hu : IsFunction E u w w) :
    ∃ t, IsFunction E t w w ∧ Tail E hz u t := by
  let p : Formula 3 := tailValue
  let a : Fin 1 → M := fun _ => u
  refine ⟨graph hz p a w w,?_ ,?_⟩
  · apply graph_function hz
    · intro i x y _ _ _ hx hy
      exact hu.1.2 _ _ _ ((tailValue_spec hz u i x).mp hx) ((tailValue_spec hz u i y).mp hy)
    · intro i hi
      obtain ⟨y,hy⟩ := hu.2 _ (succ_mem_omega hz hi)
      exact ⟨y,(rel_typed hz hu.1.1 hy).2,(tailValue_spec hz u i y).mpr hy⟩
  · intro i y hi
    rw [rel_graph hz,tailValue_spec hz]
    exact ⟨fun h => h.2.2,fun h => ⟨hi,(rel_typed hz hu.1.1 h).2,h⟩⟩

theorem succ_lt_succ {i j : M} (hj : E j w) (hij : E i j) :
    E (succ hz i) (succ hz j) := by
  have hj' := natural_isOrdinal hz hj
  have hi' := isOrdinal_of_mem hj' hij
  have hsub : Subset E (succ hz i) j := by
    intro k hk
    rcases (mem_succ hz _ _).mp hk with h|h
    · exact hj'.1 i hij k h
    · exact h.symm ▸ hij
  exact (mem_succ hz _ _).mpr ((ordinal_subset_initial hz (isOrdinal_succ hz hi') hj' hsub).symm)

theorem tail_increasing {u t : M} (ht : IsFunction E t w w)
    (h : Tail E hz u t) (hu : Increasing E u) : Increasing E t := by
  intro i j x y hx hy hij
  have hi := (rel_typed hz ht.1.1 hx).1
  have hj := (rel_typed hz ht.1.1 hy).1
  exact hu _ _ _ _ ((h i x hi).mp hx) ((h j y hj).mp hy) (succ_lt_succ hz hj hij)

theorem below_tail {u t : M} (hu : IsFunction E u w w)
    (h : Tail E hz u t) (hi : Increasing E u) : PointwiseLE E u t := by
  intro i x y hx hy
  exact Or.inr (hi _ _ _ _ hx ((h i y (rel_typed hz hu.1.1 hx).1).mp hy)
    ((mem_succ hz _ _).mpr (Or.inr rfl)))

def MinAt (E : M → M → Prop) (u v i m : M) : Prop :=
  ∃ x y, Rel E u i x ∧ Rel E v i y ∧
    ((m = x ∧ Le E x y) ∨ (m = y ∧ Le E y x))

def minFormula : Formula 4 :=
  ((relAt 4 2 1).and ((relAt 5 2 0).and
    (((Formula.equal 3 1).and (leAt 1 0)).or ((Formula.equal 3 0).and (leAt 0 1))))).exists_.exists_

theorem min_spec (a : Fin 4 → M) :
    Realize E minFormula a ↔ MinAt E (a 2) (a 3) (a 0) (a 1) := by
  simp only [minFormula,realize_exists,realize_and,realize_or,Realize,realize_leAt,realize_relAt]
  rfl

include hz in
theorem le_antisymm {x y : M} (h : Le E x y) (h' : Le E y x) (hy : IsOrdinal E y) : x = y := by
  rcases h with h|h
  · exact h
  · rcases h' with he|hyx
    · exact he.symm
    · exact (not_mem_self hz _ (hy.1 _ h _ hyx)).elim

theorem exists_min {u v : M} (hu : IsFunction E u w w) (hv : IsFunction E v w w) :
    ∃ m, IsFunction E m w w ∧ ∀ i z, Rel E m i z ↔ E i w ∧ E z w ∧ MinAt E u v i z := by
  let a := extend u (extend v Fin.elim0)
  have spec i z : Realize E minFormula (extend i (extend z a)) ↔ MinAt E u v i z := min_spec _
  refine ⟨graph hz minFormula a w w,?_ ,?_⟩
  · apply graph_function hz
    · intro i x y _ _ _ hx hy
      obtain ⟨u₁,v₁,hu₁,hv₁,hm₁⟩ := (spec i x).mp hx
      obtain ⟨u₂,v₂,hu₂,hv₂,hm₂⟩ := (spec i y).mp hy
      have e₁ := hu.1.2 _ _ _ hu₁ hu₂
      have e₂ := hv.1.2 _ _ _ hv₁ hv₂
      subst u₂ v₂
      rcases hm₁ with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases hm₂ with ⟨rfl,h'⟩|⟨rfl,h'⟩
      · rfl
      · exact le_antisymm hz h h' (natural_isOrdinal hz (rel_typed hz hv.1.1 hv₁).2)
      · exact le_antisymm hz h h' (natural_isOrdinal hz (rel_typed hz hu.1.1 hu₁).2)
      · rfl
    · intro i hi
      obtain ⟨x,hx⟩ := hu.2 i hi
      obtain ⟨y,hy⟩ := hv.2 i hi
      have hxw := (rel_typed hz hu.1.1 hx).2
      have hyw := (rel_typed hz hv.1.1 hy).2
      rcases ordinal_trichotomy hz (natural_isOrdinal hz hxw) (natural_isOrdinal hz hyw) with h|h|h
      · exact ⟨x,hxw,(spec _ _).mpr ⟨x,y,hx,hy,Or.inl ⟨rfl,Or.inr h⟩⟩⟩
      · exact ⟨x,hxw,(spec _ _).mpr ⟨x,y,hx,hy,Or.inl ⟨rfl,Or.inl h⟩⟩⟩
      · exact ⟨y,hyw,(spec _ _).mpr ⟨x,y,hx,hy,Or.inr ⟨rfl,Or.inr h⟩⟩⟩
  · intro i z
    rw [rel_graph hz,spec]

theorem min_increasing {u v m : M} (hu : IsFunction E u w w) (hv : IsFunction E v w w)
    (hui : Increasing E u) (hvi : Increasing E v)
    (hm : ∀ i z, Rel E m i z → MinAt E u v i z) : Increasing E m := by
  intro i j x y hx hy hij
  obtain ⟨x₁,x₂,hx₁,hx₂,hx'⟩ := hm i x hx
  obtain ⟨y₁,y₂,hy₁,hy₂,hy'⟩ := hm j y hy
  have h₁ := hui _ _ _ _ hx₁ hy₁ hij
  have h₂ := hvi _ _ _ _ hx₂ hy₂ hij
  have ho₁ := natural_isOrdinal hz (rel_typed hz hu.1.1 hy₁).2
  have ho₂ := natural_isOrdinal hz (rel_typed hz hv.1.1 hy₂).2
  rcases hx' with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases hy' with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact h₁
  · exact le_lt ho₂ h h₂
  · exact le_lt ho₁ h h₁
  · exact h₂

theorem min_below {u v m : M} (hu : IsFunction E u w w) (hv : IsFunction E v w w)
    (hm : ∀ i z, Rel E m i z → MinAt E u v i z) :
    PointwiseLE E m u ∧ PointwiseLE E m v := by
  constructor
  · intro i x y hx hy
    obtain ⟨a,b,ha,_,h⟩ := hm i x hx
    have e : a = y := hu.1.2 _ _ _ ha hy
    subst a
    rcases h with ⟨rfl,_⟩|⟨rfl,h⟩
    · exact Or.inl rfl
    · exact h
  · intro i x y hx hy
    obtain ⟨a,b,_,hb,h⟩ := hm i x hx
    have e : b = y := hv.1.2 _ _ _ hb hy
    subst b
    rcases h with ⟨rfl,h⟩|⟨rfl,_⟩
    · exact h
    · exact Or.inl rfl

/-- The sequence used for a neighbor color in the manuscript. In addition
to lying below both inputs it is increasing. A sequence below both tails
lies below the tail of this minimum. -/
theorem minimum_compatible {u v t tv : M} (hu : IsFunction E u w w) (hv : IsFunction E v w w)
    (hui : Increasing E u) (hvi : Increasing E v)
    (ht : Tail E hz u t) (htv : Tail E hz v tv) (hvt : PointwiseLE E v t) :
    ∃ m tm, IsFunction E m w w ∧ IsFunction E tm w w ∧ Increasing E m ∧
      Tail E hz m tm ∧ PointwiseLE E m u ∧ PointwiseLE E m tv ∧ PointwiseLE E v tm := by
  obtain ⟨m,hm,hm'⟩ := exists_min hz hu hv
  obtain ⟨tm,htm,htm'⟩ := exists_tail hz hm
  have hmin i x hx := ((hm' i x).mp hx).2.2
  obtain ⟨hmu,hmv⟩ := min_below hz hu hv hmin
  refine ⟨m,tm,hm,htm,min_increasing hz hu hv hui hvi hmin,htm',hmu,?_,?_⟩
  · intro i x y hx hy
    have hi := (rel_typed hz hm.1.1 hx).1
    obtain ⟨z,hz'⟩ := hv.2 _ hi
    exact le_trans (hmv _ _ _ hx hz') (below_tail hz hv htv hvi _ _ _ hz' hy)
      (natural_isOrdinal hz (rel_typed hz hv.1.1 ((htv _ _ hi).mp hy)).2)
  · intro i x y hx hy
    have hi := (rel_typed hz hv.1.1 hx).1
    obtain ⟨a,b,ha,hb,h⟩ := hmin _ _ ((htm' i y hi).mp hy)
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact hvt _ _ _ hx ((ht _ _ hi).mpr ha)
    · exact below_tail hz hv htv hvi _ _ _ hx ((htv _ _ hi).mpr hb)

theorem pointwise_trans {u v t : M}
    (hu : IsFunction E u w w) (hv : IsFunction E v w w) (ht : IsFunction E t w w)
    (h₁ : PointwiseLE E u v) (h₂ : PointwiseLE E v t) : PointwiseLE E u t := by
  intro i x y hx hy
  obtain ⟨z,hz'⟩ := hv.2 _ (rel_typed hz hu.1.1 hx).1
  exact le_trans (h₁ i x z hx hz') (h₂ i z y hz' hy)
    (natural_isOrdinal hz (rel_typed hz ht.1.1 hy).2)

theorem tail_mono {u v tu tv : M} (htu : IsFunction E tu w w)
    (hu : Tail E hz u tu) (hv : Tail E hz v tv) (hle : PointwiseLE E u v) :
    PointwiseLE E tu tv := by
  intro i x y hx hy
  have hi := (rel_typed hz htu.1.1 hx).1
  exact hle _ _ _ ((hu i x hi).mp hx) ((hv i y hi).mp hy)

/-- The compatible indices below u are exactly those whose potential
neighbors have index at most the tail of u. -/
theorem neighbor_index_iff {u v tu tv : M}
    (hu : IsFunction E u w w) (hv : IsFunction E v w w)
    (hui : Increasing E u) (hvi : Increasing E v)
    (htu : IsFunction E tu w w) (ht : Tail E hz u tu) (htv : Tail E hz v tv) :
    PointwiseLE E v tu ↔
      ∃ s ts, IsFunction E s w w ∧ IsFunction E ts w w ∧ Increasing E s ∧
        Tail E hz s ts ∧ PointwiseLE E s u ∧ PointwiseLE E s tv ∧ PointwiseLE E v ts := by
  refine ⟨minimum_compatible hz hu hv hui hvi ht htv,?_⟩
  rintro ⟨s,ts,_,hs,_,hts,hsu,_,hvts⟩
  exact pointwise_trans hz hv hs htu hvts (tail_mono hz hs hts ht hsu)

end Boffa.InternalSequenceOrder
