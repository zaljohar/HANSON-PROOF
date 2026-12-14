import Boffa.GraphMaps
import Boffa.RecordCoding
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn

/-!
# Concrete records of tuples relative to a fixed support

For finite index types `I` and `J`, a `TupleRecord Color I J` is a finite table:
input colors, equality and adjacency between input entries, and equality and
adjacency between input entries and support entries. Support colors and the
support's internal diagram are deliberately omitted. The support is the same
on both sides of every comparison, so those omitted data already agree.

The definition uses Boolean bits, not an assumed orbit classifier. Equality of
these actual records is proved equivalent to equality of the full colored
graph diagrams on the input together with the fixed support. Repeated entries
in either tuple are allowed.

The generic orbit theorem states its finite homogeneity premise explicitly.
Its consequence for supported subsets uses the actual `Boffa.recordSet`.
All finite indices and records here are external Lean objects; no internal
rank bound or interpretation in a nonstandard set model is asserted.
-/

namespace Boffa.TupleRecords

universe u v w z

variable {V : Type u} {Color : Type v} {I : Type w} {J : Type z}

/-- The concrete finite tables used to compare an input with a fixed support.
There is intentionally no field containing support colors. -/
@[ext] structure TupleRecord (Color : Type v) (I : Type w) (J : Type z) where
  inputColors : I → Color
  inputEqual : I → I → Bool
  inputAdj : I → I → Bool
  crossEqual : I → J → Bool
  crossAdj : I → J → Bool

/-- The record of the input tuple `x` relative to the support tuple `b`. -/
noncomputable def record (color : V → Color) (adj : V → V → Prop)
    (x : I → V) (b : J → V) : TupleRecord Color I J := by
  classical
  exact {
    inputColors := fun i => color (x i)
    inputEqual := fun i j => decide (x i = x j)
    inputAdj := fun i j => decide (adj (x i) (x j))
    crossEqual := fun i j => decide (x i = b j)
    crossAdj := fun i j => decide (adj (x i) (b j)) }

/-- Equality of records is exactly equality of the five recorded tables. -/
theorem record_eq_iff (color : V → Color) (adj : V → V → Prop)
    (x y : I → V) (b : J → V) :
    record color adj x b = record color adj y b ↔
      (∀ i, color (x i) = color (y i)) ∧
      (∀ i j, x i = x j ↔ y i = y j) ∧
      (∀ i j, adj (x i) (x j) ↔ adj (y i) (y j)) ∧
      (∀ i j, x i = b j ↔ y i = b j) ∧
      (∀ i j, adj (x i) (b j) ↔ adj (y i) (b j)) := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact congrArg (fun r => r.inputColors i) h
    · intro i j
      exact decide_eq_decide.mp (congrArg (fun r => r.inputEqual i j) h)
    · intro i j
      exact decide_eq_decide.mp (congrArg (fun r => r.inputAdj i j) h)
    · intro i j
      exact decide_eq_decide.mp (congrArg (fun r => r.crossEqual i j) h)
    · intro i j
      exact decide_eq_decide.mp (congrArg (fun r => r.crossAdj i j) h)
  · rintro ⟨hc, he, ha, hce, hca⟩
    apply TupleRecord.ext
    · exact funext hc
    · exact funext fun i => funext fun j => decide_eq_decide.mpr (he i j)
    · exact funext fun i => funext fun j => decide_eq_decide.mpr (ha i j)
    · exact funext fun i => funext fun j => decide_eq_decide.mpr (hce i j)
    · exact funext fun i => funext fun j => decide_eq_decide.mpr (hca i j)

/-- Join the input and support as an indexed tuple, without deleting repeats. -/
def withSupport (x : I → V) (b : J → V) : I ⊕ J → V := Sum.elim x b

/-- Matching concrete records supplies the entire colored graph diagram on
the inputs together with the unchanged support. The reverse cross-adjacency
direction follows from symmetry, rather than being silently assumed. -/
theorem samePattern_of_record_eq (color : V → Color) (adj : V → V → Prop)
    (hsymm : Symmetric adj) (x y : I → V) (b : J → V)
    (h : record color adj x b = record color adj y b) :
    ColoredGraph.SamePattern color adj (withSupport x b) (withSupport y b) := by
  obtain ⟨hc, he, ha, hce, hca⟩ := (record_eq_iff color adj x y b).mp h
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i with
    | inl i =>
        cases j with
        | inl j => exact he i j
        | inr j => exact hce i j
    | inr i =>
        cases j with
        | inl j => exact eq_comm.trans ((hce j i).trans eq_comm)
        | inr j => exact Iff.rfl
  · intro i
    cases i with
    | inl i => exact hc i
    | inr j => rfl
  · intro i j
    cases i with
    | inl i =>
        cases j with
        | inl j => exact ha i j
        | inr j => exact hca i j
    | inr i =>
        cases j with
        | inl j =>
            exact ⟨fun h => hsymm ((hca j i).mp (hsymm h)),
              fun h => hsymm ((hca j i).mpr (hsymm h))⟩
        | inr j => exact Iff.rfl

/-- Conversely, the full diagram determines every recorded table. -/
theorem record_eq_of_samePattern (color : V → Color) (adj : V → V → Prop)
    (x y : I → V) (b : J → V)
    (h : ColoredGraph.SamePattern color adj (withSupport x b) (withSupport y b)) :
    record color adj x b = record color adj y b := by
  apply (record_eq_iff color adj x y b).mpr
  exact ⟨fun i => h.color_eq (.inl i),
    fun i j => h.eq_iff (.inl i) (.inl j),
    fun i j => h.adj_iff (.inl i) (.inl j),
    fun i j => h.eq_iff (.inl i) (.inr j),
    fun i j => h.adj_iff (.inl i) (.inr j)⟩

theorem record_eq_iff_samePattern (color : V → Color) (adj : V → V → Prop)
    (hsymm : Symmetric adj) (x y : I → V) (b : J → V) :
    record color adj x b = record color adj y b ↔
      ColoredGraph.SamePattern color adj (withSupport x b) (withSupport y b) :=
  ⟨samePattern_of_record_eq color adj hsymm x y b,
    record_eq_of_samePattern color adj x y b⟩

/-- The pointwise action of a graph automorphism on an indexed tuple. -/
def mapTuple {color : V → Color} {adj : V → V → Prop}
    (g : ColoredGraph.Automorphism color adj) (x : I → V) : I → V :=
  fun i => g (x i)

/-- Fixing the support means fixing each of its entries, including repetitions. -/
def FixesSupport {color : V → Color} {adj : V → V → Prop}
    (g : ColoredGraph.Automorphism color adj) (b : J → V) : Prop :=
  ∀ j, g (b j) = b j

/-- Support invariance for a set of indexed tuples under the actual graph
automorphisms. This is the explicit meaning used in the representation theorem. -/
def Supported (color : V → Color) (adj : V → V → Prop)
    (b : J → V) (Y : Set (I → V)) : Prop :=
  ∀ g : ColoredGraph.Automorphism color adj, FixesSupport g b →
    ∀ x, (x ∈ Y ↔ mapTuple g x ∈ Y)

/-- The finite homogeneity premise is used only on the joined input/support
tuple. Every other step, including its repeated-entry consistency, is proved. -/
theorem exists_automorphism_of_record_eq
    (color : V → Color) (adj : V → V → Prop) (hsymm : Symmetric adj)
    (extend : ∀ a c : I ⊕ J → V, ColoredGraph.SamePattern color adj a c →
      ∃ g : ColoredGraph.Automorphism color adj, ∀ i, g (a i) = c i)
    (x y : I → V) (b : J → V)
    (h : record color adj x b = record color adj y b) :
    ∃ g : ColoredGraph.Automorphism color adj,
      FixesSupport g b ∧ mapTuple g x = y := by
  obtain ⟨g, hg⟩ := extend (withSupport x b) (withSupport y b)
    (samePattern_of_record_eq color adj hsymm x y b h)
  refine ⟨g, ?_, ?_⟩
  · intro j
    exact hg (.inr j)
  · funext i
    exact hg (.inl i)

/-- A supported subset is constant on the concrete record classes once the
specified finite graph diagrams extend to automorphisms. -/
theorem record_constancy_of_supported
    (color : V → Color) (adj : V → V → Prop) (hsymm : Symmetric adj)
    (extend : ∀ a c : I ⊕ J → V, ColoredGraph.SamePattern color adj a c →
      ∃ g : ColoredGraph.Automorphism color adj, ∀ i, g (a i) = c i)
    (b : J → V) (Y : Set (I → V)) (hY : Supported color adj b Y)
    (x y : I → V) (h : record color adj x b = record color adj y b) :
    x ∈ Y ↔ y ∈ Y := by
  obtain ⟨g, hfix, hxy⟩ := exists_automorphism_of_record_eq color adj hsymm extend x y b h
  simpa [hxy] using hY g hfix x

/-- The actual set of realized records represents a supported subset. -/
theorem mem_recordSet_iff_of_supported
    (color : V → Color) (adj : V → V → Prop) (hsymm : Symmetric adj)
    (extend : ∀ a c : I ⊕ J → V, ColoredGraph.SamePattern color adj a c →
      ∃ g : ColoredGraph.Automorphism color adj, ∀ i, g (a i) = c i)
    (b : J → V) (Y : Set (I → V)) (hY : Supported color adj b Y) (x : I → V) :
    record color adj x b ∈ Boffa.recordSet (record color adj) b Y ↔ x ∈ Y := by
  exact Boffa.mem_recordSet_iff (record color adj) b Y
    (record_constancy_of_supported color adj hsymm extend b Y hY) x

/-- Support entries with uniformly false cross-equality and cross-adjacency
bits can be deleted when comparing records of admissible inputs. -/
theorem record_eq_of_restricted_support
    (color : V → Color) (adj : V → V → Prop) (b : J → V)
    (keep : J → Prop) (x y : I → V)
    (hx : ∀ i j, ¬ keep j → x i ≠ b j ∧ ¬ adj (x i) (b j))
    (hy : ∀ i j, ¬ keep j → y i ≠ b j ∧ ¬ adj (y i) (b j))
    (h : record color adj x (fun j : {j // keep j} => b j.val) =
      record color adj y (fun j : {j // keep j} => b j.val)) :
    record color adj x b = record color adj y b := by
  classical
  obtain ⟨hc, he, ha, hce, hca⟩ := (record_eq_iff color adj x y
    (fun j : {j // keep j} => b j.val)).mp h
  apply (record_eq_iff color adj x y b).mpr
  refine ⟨hc, he, ha, ?_, ?_⟩
  · intro i j
    by_cases hj : keep j
    · exact hce i ⟨j, hj⟩
    · exact iff_of_false (hx i j hj).1 (hy i j hj).1
  · intro i j
    by_cases hj : keep j
    · exact hca i ⟨j, hj⟩
    · exact iff_of_false (hx i j hj).2 (hy i j hj).2

/-- Restricting the support retains all the compared columns. -/
theorem record_eq_restricted_support
    (color : V → Color) (adj : V → V → Prop) (b : J → V)
    (keep : J → Prop) (x y : I → V)
    (h : record color adj x b = record color adj y b) :
    record color adj x (fun j : {j // keep j} => b j.val) =
      record color adj y (fun j : {j // keep j} => b j.val) := by
  obtain ⟨hc, he, ha, hce, hca⟩ := (record_eq_iff color adj x y b).mp h
  apply (record_eq_iff color adj x y _).mpr
  exact ⟨hc, he, ha, fun i j => hce i j.val, fun i j => hca i j.val⟩

/-- A single record type for every input and support length. Both lengths are
explicit tags, so different arities cannot be silently identified. -/
abbrev ListRecord (Color : Type v) :=
  Σ n : ℕ, Σ k : ℕ, TupleRecord Color (Fin n) (Fin k)

/-- Finite tuples with their length retained as data. -/
abbrev PackedTuple (V : Type u) := Σ n : ℕ, Fin n → V

noncomputable def packedRecord (color : V → Color) (adj : V → V → Prop)
    (x b : PackedTuple V) : ListRecord Color :=
  ⟨x.1, b.1, record color adj x.2 b.2⟩

/-- The concrete variable-length record of two actual Lean lists. -/
noncomputable def listRecord (color : V → Color) (adj : V → V → Prop)
    (x b : List V) : ListRecord Color :=
  packedRecord color adj (List.equivSigmaTuple x) (List.equivSigmaTuple b)

theorem input_length_eq_of_listRecord_eq
    (color : V → Color) (adj : V → V → Prop) (x y b c : List V)
    (h : listRecord color adj x b = listRecord color adj y c) :
    x.length = y.length := congrArg Sigma.fst h

theorem support_length_eq_of_listRecord_eq
    (color : V → Color) (adj : V → V → Prop) (x y b c : List V)
    (h : listRecord color adj x b = listRecord color adj y c) :
    b.length = c.length := congrArg (fun r => r.2.1) h

/-- The precise finite homogeneity principle used below. This definition does
not assert that the principle holds for an arbitrary graph. -/
def FiniteListHomogeneous (color : V → Color) (adj : V → V → Prop) : Prop :=
  ∀ n k : ℕ, ∀ a c : Fin n ⊕ Fin k → V,
    ColoredGraph.SamePattern color adj a c →
      ∃ g : ColoredGraph.Automorphism color adj, ∀ i, g (a i) = c i

/-- Matching length-tagged records gives an orbit map on packed finite tuples. -/
theorem exists_automorphism_of_packedRecord_eq
    (color : V → Color) (adj : V → V → Prop) (hsymm : Symmetric adj)
    (extend : FiniteListHomogeneous color adj) (x y b : PackedTuple V)
    (h : packedRecord color adj x b = packedRecord color adj y b) :
    ∃ g : ColoredGraph.Automorphism color adj,
      (∀ j, g (b.2 j) = b.2 j) ∧
        (List.ofFn x.2).map g = List.ofFn y.2 := by
  rcases x with ⟨n, x⟩
  rcases y with ⟨m, y⟩
  rcases b with ⟨k, b⟩
  have hnm : n = m := congrArg Sigma.fst h
  subst m
  have hinner :
      (⟨k, record color adj x b⟩ : Σ k : ℕ, TupleRecord Color (Fin n) (Fin k)) =
        ⟨k, record color adj y b⟩ :=
    sigma_mk_injective (β := fun n : ℕ => Σ k : ℕ, TupleRecord Color (Fin n) (Fin k)) h
  have hr : record color adj x b = record color adj y b :=
    sigma_mk_injective (β := fun k : ℕ => TupleRecord Color (Fin n) (Fin k)) hinner
  obtain ⟨g, hfix, hmap⟩ :=
    exists_automorphism_of_record_eq color adj hsymm (extend n k) x y b hr
  refine ⟨g, hfix, ?_⟩
  rw [List.map_ofFn]
  exact congrArg List.ofFn hmap

/-- Equal records of actual lists supply an automorphism fixing every support
vertex and mapping the entire input list, including its order and repetitions. -/
theorem exists_automorphism_of_listRecord_eq
    (color : V → Color) (adj : V → V → Prop) (hsymm : Symmetric adj)
    (extend : FiniteListHomogeneous color adj) (x y b : List V)
    (h : listRecord color adj x b = listRecord color adj y b) :
    ∃ g : ColoredGraph.Automorphism color adj,
      (∀ v ∈ b, g v = v) ∧ x.map g = y := by
  obtain ⟨g, hfix, hmap⟩ := exists_automorphism_of_packedRecord_eq color adj hsymm extend
    (List.equivSigmaTuple x) (List.equivSigmaTuple y) (List.equivSigmaTuple b) h
  refine ⟨g, ?_, ?_⟩
  · intro v hv
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv
    exact hfix j
  · change (List.ofFn x.get).map g = List.ofFn y.get at hmap
    simpa only [List.ofFn_get] using hmap

/-- Support invariance for sets of variable-length lists. -/
def ListSupported (color : V → Color) (adj : V → V → Prop)
    (b : List V) (Y : Set (List V)) : Prop :=
  ∀ g : ColoredGraph.Automorphism color adj, (∀ v ∈ b, g v = v) →
    ∀ x, (x ∈ Y ↔ x.map g ∈ Y)

/-- Supported list subsets are constant on the concrete length-tagged records. -/
theorem listRecord_constancy_of_supported
    (color : V → Color) (adj : V → V → Prop) (hsymm : Symmetric adj)
    (extend : FiniteListHomogeneous color adj) (b : List V)
    (Y : Set (List V)) (hY : ListSupported color adj b Y)
    (x y : List V) (h : listRecord color adj x b = listRecord color adj y b) :
    x ∈ Y ↔ y ∈ Y := by
  obtain ⟨g, hfix, hmap⟩ :=
    exists_automorphism_of_listRecord_eq color adj hsymm extend x y b h
  simpa [hmap] using hY g hfix x

/-- A single set of length-tagged records represents every supported list
subset, over all input lengths at once. The set is the actual `recordSet`. -/
theorem mem_listRecordSet_iff_of_supported
    (color : V → Color) (adj : V → V → Prop) (hsymm : Symmetric adj)
    (extend : FiniteListHomogeneous color adj) (b : List V)
    (Y : Set (List V)) (hY : ListSupported color adj b Y) (x : List V) :
    listRecord color adj x b ∈ Boffa.recordSet (listRecord color adj) b Y ↔ x ∈ Y := by
  exact Boffa.mem_recordSet_iff (listRecord color adj) b Y
    (listRecord_constancy_of_supported color adj hsymm extend b Y hY) x

/-- A support column may be recovered from a retained equal vertex, or filled
with false equality/adjacency bits when it is invisible to both inputs. -/
theorem record_eq_of_support_cover
    {J' : Type*} (color : V → Color) (adj : V → V → Prop)
    (x y : I → V) (b : J → V) (c : J' → V)
    (hcover : ∀ j, (∃ k, c k = b j) ∨
      ((∀ i, x i ≠ b j ∧ ¬ adj (x i) (b j)) ∧
       (∀ i, y i ≠ b j ∧ ¬ adj (y i) (b j))))
    (h : record color adj x c = record color adj y c) :
    record color adj x b = record color adj y b := by
  obtain ⟨hc, he, ha, hce, hca⟩ := (record_eq_iff color adj x y c).mp h
  apply (record_eq_iff color adj x y b).mpr
  refine ⟨hc, he, ha, ?_, ?_⟩
  · intro i j
    rcases hcover j with ⟨k, hk⟩ | ⟨hx, hy⟩
    · simpa [hk] using hce i k
    · exact iff_of_false (hx i).1 (hy i).1
  · intro i j
    rcases hcover j with ⟨k, hk⟩ | ⟨hx, hy⟩
    · simpa [hk] using hca i k
    · exact iff_of_false (hx i).2 (hy i).2

theorem packedRecord_eq_of_support_cover
    (color : V → Color) (adj : V → V → Prop) (x y b c : PackedTuple V)
    (hcover : ∀ j, (∃ k, c.2 k = b.2 j) ∨
      ((∀ i, x.2 i ≠ b.2 j ∧ ¬ adj (x.2 i) (b.2 j)) ∧
       (∀ i, y.2 i ≠ b.2 j ∧ ¬ adj (y.2 i) (b.2 j))))
    (h : packedRecord color adj x c = packedRecord color adj y c) :
    packedRecord color adj x b = packedRecord color adj y b := by
  rcases x with ⟨n, x⟩
  rcases y with ⟨m, y⟩
  rcases b with ⟨k, b⟩
  rcases c with ⟨l, c⟩
  have hnm : n = m := congrArg Sigma.fst h
  subst m
  have hinner :
      (⟨l, record color adj x c⟩ : Σ l : ℕ, TupleRecord Color (Fin n) (Fin l)) =
        ⟨l, record color adj y c⟩ :=
    sigma_mk_injective (β := fun n : ℕ => Σ l : ℕ, TupleRecord Color (Fin n) (Fin l)) h
  have hr : record color adj x c = record color adj y c :=
    sigma_mk_injective (β := fun l : ℕ => TupleRecord Color (Fin n) (Fin l)) hinner
  have hb := record_eq_of_support_cover color adj x y b c hcover hr
  exact congrArg (fun r => (⟨n, ⟨k, r⟩⟩ : ListRecord Color)) hb

/-- The support-cover argument for actual variable-length input lists. -/
theorem listRecord_eq_of_support_cover
    (color : V → Color) (adj : V → V → Prop) (x y b c : List V)
    (hcover : ∀ v ∈ b, v ∈ c ∨
      ((∀ w ∈ x, w ≠ v ∧ ¬ adj w v) ∧
       (∀ w ∈ y, w ≠ v ∧ ¬ adj w v)))
    (h : listRecord color adj x c = listRecord color adj y c) :
    listRecord color adj x b = listRecord color adj y b := by
  apply packedRecord_eq_of_support_cover color adj
    (List.equivSigmaTuple x) (List.equivSigmaTuple y)
    (List.equivSigmaTuple b) (List.equivSigmaTuple c) ?_ h
  intro j
  rcases hcover (b.get j) (List.get_mem ..) with hc | ⟨hx, hy⟩
  · exact Or.inl (List.mem_iff_get.mp hc)
  · exact Or.inr ⟨fun i => hx (x.get i) (List.get_mem ..),
      fun i => hy (y.get i) (List.get_mem ..)⟩

/-- Retain exactly the support vertices selected by a predicate, in order. -/
noncomputable def trimSupport (keep : V → Prop) (b : List V) : List V := by
  classical
  exact b.filter (fun v => decide (keep v))

@[simp] theorem mem_trimSupport (keep : V → Prop) (b : List V) (v : V) :
    v ∈ trimSupport keep b ↔ v ∈ b ∧ keep v := by
  classical
  simp [trimSupport]

/-- Lists all of whose entries belong to the specified region. -/
def ListsIn (U : Set V) : Set (List V) := {x | ∀ v ∈ x, v ∈ U}

/-- Uniform invisibility of deleted support vertices lets one restore the
full record from a comparison of the trimmed records. -/
theorem listRecord_eq_of_trimmed_support
    (color : V → Color) (adj : V → V → Prop) (U : Set V) (keep : V → Prop)
    (hinvisible : ∀ w ∈ U, ∀ v, ¬ keep v → w ≠ v ∧ ¬ adj w v)
    (x y b : List V) (hx : x ∈ ListsIn U) (hy : y ∈ ListsIn U)
    (h : listRecord color adj x (trimSupport keep b) =
      listRecord color adj y (trimSupport keep b)) :
    listRecord color adj x b = listRecord color adj y b := by
  classical
  apply listRecord_eq_of_support_cover color adj x y b (trimSupport keep b) ?_ h
  intro v hv
  by_cases hkeep : keep v
  · exact Or.inl ((mem_trimSupport keep b v).mpr ⟨hv, hkeep⟩)
  · exact Or.inr ⟨fun w hw => hinvisible w (hx w hw) v hkeep,
      fun w hw => hinvisible w (hy w hw) v hkeep⟩

/-- On admissible inputs, the actual set of trimmed records still represents
a subset supported by the original support. The subset must itself consist
of admissible inputs, so witnesses extracted from `recordSet` are covered. -/
theorem mem_trimmed_recordSet_iff_of_supported
    (color : V → Color) (adj : V → V → Prop) (hsymm : Symmetric adj)
    (extend : FiniteListHomogeneous color adj) (U : Set V) (keep : V → Prop)
    (hinvisible : ∀ w ∈ U, ∀ v, ¬ keep v → w ≠ v ∧ ¬ adj w v)
    (b : List V) (Y : Set (List V)) (hYU : Y ⊆ ListsIn U)
    (hY : ListSupported color adj b Y) (x : List V) (hx : x ∈ ListsIn U) :
    listRecord color adj x (trimSupport keep b) ∈
        Boffa.recordSet (listRecord color adj) (trimSupport keep b) Y ↔ x ∈ Y := by
  constructor
  · rintro ⟨y, hy, heq⟩
    have hfull := listRecord_eq_of_trimmed_support color adj U keep hinvisible
      y x b (hYU hy) hx heq
    exact (listRecord_constancy_of_supported color adj hsymm extend b Y hY y x hfull).mp hy
  · intro hxY
    exact ⟨x, hxY, rfl⟩

end Boffa.TupleRecords
