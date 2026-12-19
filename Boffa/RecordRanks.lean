import Boffa.RecordRegions

/-!
# Concrete set codes and ordinal bounds for records

All codes in this module are actual ambient `ZFSet` values. Naturals use von
Neumann codes, ordered pairs use Kuratowski pairs, and lists use nested ordered
pairs. The cumulative hierarchy construction proves the needed universe
smallness facts instead of assuming that a class of records can be collected.

These are facts about the ambient well-founded `ZFSet` construction. They do
not interpret these codes or their ranks inside an arbitrary nonstandard `W`.
-/

namespace Boffa.RecordRanks

open Ordinal Order
open scoped ZFSet

universe u

/-- The ambient cumulative hierarchy, constructed by ordinal recursion. -/
noncomputable def hierarchy (a : Ordinal.{u}) : ZFSet.{u} :=
  ⋃₀ (ZFSet.range fun b : Set.Iio a => ZFSet.powerset (hierarchy b.val))
termination_by a
decreasing_by exact b.property

/-- Membership in the constructed hierarchy is exactly the strict rank bound. -/
theorem mem_hierarchy (a : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ hierarchy a ↔ ZFSet.rank x < a := by
  rw [hierarchy]
  constructor
  · intro hx
    obtain ⟨z, hz, hxz⟩ := ZFSet.mem_sUnion.mp hx
    obtain ⟨b, rfl⟩ := ZFSet.mem_range.mp hz
    have hsub := ZFSet.mem_powerset.mp hxz
    have hrank : ZFSet.rank x ≤ b.val :=
      ZFSet.rank_le_iff.mpr fun y hy => (mem_hierarchy b.val y).mp (hsub hy)
    exact hrank.trans_lt b.property
  · intro hx
    apply ZFSet.mem_sUnion.mpr
    refine ⟨ZFSet.powerset (hierarchy (ZFSet.rank x)), ?_, ?_⟩
    · exact ZFSet.mem_range.mpr ⟨⟨ZFSet.rank x, hx⟩, rfl⟩
    · apply ZFSet.mem_powerset.mpr
      intro y hy
      exact (mem_hierarchy (ZFSet.rank x) y).mpr (ZFSet.rank_lt_of_mem hy)
termination_by a
decreasing_by
  · exact b.property
  · exact hx

/-- Bounded-rank classes are small in the same universe as their sets. -/
instance small_rank_lt (a : Ordinal.{u}) :
    Small.{u} {x : ZFSet.{u} // ZFSet.rank x < a} := by
  have heq : {x : ZFSet.{u} | ZFSet.rank x < a} = (hierarchy a).toSet := by
    ext x
    exact (mem_hierarchy a x).symm
  change Small.{u} ({x : ZFSet.{u} | ZFSet.rank x < a} : Set ZFSet.{u})
  rw [heq]
  exact ZFSet.small_coe (hierarchy a)

/-- The concrete von Neumann code of a natural number. -/
def natCode : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (natCode n) (natCode n)

@[simp] theorem rank_natCode (n : ℕ) : ZFSet.rank (natCode.{u} n) = (n : Ordinal.{u}) := by
  induction n with
  | zero => simp [natCode]
  | succ n ih =>
      simp only [natCode, ZFSet.rank_insert, ih, Nat.cast_succ]
      exact max_eq_left (Order.le_succ _)

theorem natCode_injective : Function.Injective (natCode.{u}) := by
  intro n m h
  have hr := congrArg ZFSet.rank h
  simpa using hr

def boolCode (b : Bool) : ZFSet.{u} := natCode (if b then 1 else 0)

theorem boolCode_injective : Function.Injective (boolCode.{u}) := by
  intro a b h
  have hn := natCode_injective h
  cases a <;> cases b <;> simp_all [boolCode]

/-- Finite pairing preserves strict bounds by a nonzero limit ordinal. -/
theorem rank_pair_lt {a : Ordinal.{u}} (ha : IsSuccLimit a) {x y : ZFSet.{u}}
    (hx : ZFSet.rank x < a) (hy : ZFSet.rank y < a) :
    ZFSet.rank (ZFSet.pair x y) < a := by
  simp only [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton]
  exact max_lt (ha.succ_lt (ha.succ_lt hx))
    (ha.succ_lt (max_lt (ha.succ_lt hx) (ha.succ_lt hy)))

theorem pair_ne_empty (x y : ZFSet.{u}) : ZFSet.pair x y ≠ ∅ := by
  intro h
  have hm : ({x} : ZFSet.{u}) ∈ ZFSet.pair x y := by simp [ZFSet.pair]
  simp [h] at hm

/-- An injective finite-list code, with the empty set as the nil marker. -/
def listCode : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | x :: xs => ZFSet.pair x (listCode xs)

theorem listCode_injective : Function.Injective (listCode.{u}) := by
  intro xs
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons y ys => exact False.elim (pair_ne_empty y (listCode ys) h.symm)
  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => exact False.elim (pair_ne_empty x (listCode xs) h)
      | cons y ys =>
          obtain ⟨hxy, htail⟩ := ZFSet.pair_inj.mp h
          exact congrArg₂ List.cons hxy (ih htail)

theorem rank_listCode_lt {a : Ordinal.{u}} (ha : IsSuccLimit a)
    (xs : List ZFSet.{u}) (hxs : ∀ x ∈ xs, ZFSet.rank x < a) :
    ZFSet.rank (listCode xs) < a := by
  induction xs with
  | nil => simpa [listCode] using ha.pos
  | cons x xs ih =>
      exact rank_pair_lt ha (hxs x (by simp)) (ih fun y hy => hxs y (by simp [hy]))

/-- A finite function is encoded by the ordered list of its values. -/
def fnCode {n : ℕ} (f : Fin n → ZFSet.{u}) : ZFSet.{u} := listCode (List.ofFn f)

theorem fnCode_injective {n : ℕ} : Function.Injective (@fnCode.{u} n) := by
  intro f g h
  exact List.ofFn_injective (listCode_injective h)

theorem rank_fnCode_lt {a : Ordinal.{u}} (ha : IsSuccLimit a) {n : ℕ}
    (f : Fin n → ZFSet.{u}) (hf : ∀ i, ZFSet.rank (f i) < a) :
    ZFSet.rank (fnCode f) < a := by
  apply rank_listCode_lt ha
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hf i

/-- A sequence is represented by its graph of ordered pairs of natural codes. -/
noncomputable def sequenceCode (f : ℕ → ℕ) : ZFSet.{u} :=
  ZFSet.range fun n => ZFSet.pair (natCode n) (natCode (f n))

theorem sequenceCode_injective : Function.Injective (sequenceCode.{u}) := by
  intro f g h
  funext n
  have hm : ZFSet.pair (natCode n) (natCode (f n)) ∈ sequenceCode g := by
    rw [← h]
    exact ZFSet.mem_range.mpr ⟨n, rfl⟩
  obtain ⟨m, hm⟩ := ZFSet.mem_range.mp hm
  obtain ⟨hnm, hval⟩ := ZFSet.pair_inj.mp hm
  have hmn : m = n := natCode_injective hnm
  subst m
  exact (natCode_injective hval).symm

theorem rank_sequenceCode_le_omega0 (f : ℕ → ℕ) :
    ZFSet.rank (sequenceCode.{u} f) ≤ omega0 := by
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
  apply rank_pair_lt isSuccLimit_omega0 <;> simp only [rank_natCode]
  · exact natCast_lt_omega0 n
  · exact natCast_lt_omega0 (f n)

/-- The displayed manuscript bounds are nonzero limit ordinals. -/
theorem rankBound_isLimit (v : IndexedGraph.Index) : IsSuccLimit (IndexedGraph.rankBound.{u} v) := by
  apply isSuccLimit_mul_left isSuccLimit_omega0
  exact_mod_cast (show 0 < v.val 0 + 2 by omega)

theorem omega0_lt_rankBound (v : IndexedGraph.Index) :
    omega0 < IndexedGraph.rankBound.{u} v := by
  have h : (1 : Ordinal.{u}) < ((v.val 0 + 2 : ℕ) : Ordinal.{u}) := by
    exact_mod_cast (show 1 < v.val 0 + 2 by omega)
  simpa only [mul_one] using! mul_lt_mul_of_pos_left h omega0_pos

theorem rankBound_mono {v w : IndexedGraph.Index} (h : v.val 0 ≤ w.val 0) :
    IndexedGraph.rankBound.{u} v ≤ IndexedGraph.rankBound.{u} w := by
  unfold IndexedGraph.rankBound
  apply mul_le_mul_of_nonneg_left _ omega0_pos.le
  exact_mod_cast (Nat.add_le_add_right h 2)

/-- Passing to the tail gives a strictly larger bound for the collected set. -/
theorem rankBound_lt_tail (v : IndexedGraph.Index) :
    IndexedGraph.rankBound.{u} v < IndexedGraph.rankBound.{u} (IndexedGraph.tailIndex v) := by
  unfold IndexedGraph.rankBound
  apply mul_lt_mul_of_pos_left _ omega0_pos
  have hv : v.val 0 < (IndexedGraph.tailIndex v).val 0 := v.property (by omega)
  exact_mod_cast (Nat.add_lt_add_right hv 2)

/-- The ambient rank-bounded labels are small without an additional premise. -/
instance small_rankedLabel (v : IndexedGraph.Index) :
    Small.{u} (IndexedGraph.RankedLabel.{u} v) := small_rank_lt _

/-- An actual input color is coded by its sequence graph and its set label. -/
noncomputable def colorCode
    (c : IndexedGraph.Color IndexedGraph.RankedLabel.{u}) : ZFSet.{u} :=
  ZFSet.pair (sequenceCode c.1.val) c.2.val

theorem colorCode_injective : Function.Injective (colorCode.{u}) := by
  rintro ⟨v, d⟩ ⟨w, e⟩ h
  obtain ⟨hi, hd⟩ := ZFSet.pair_inj.mp h
  have hvw : v = w := Subtype.ext (sequenceCode_injective hi)
  subst w
  have hde : d = e := Subtype.ext hd
  subst e
  rfl

theorem rank_colorCode_lt (v : IndexedGraph.Index)
    (c : IndexedGraph.Color IndexedGraph.RankedLabel.{u})
    (hc : IndexedGraph.belowColor v c) :
    ZFSet.rank (colorCode c) < IndexedGraph.rankBound v := by
  apply rank_pair_lt (rankBound_isLimit v)
  · exact (rank_sequenceCode_le_omega0 c.1.val).trans_lt (omega0_lt_rankBound v)
  · exact c.2.property.trans_le (rankBound_mono (hc 0))

theorem rank_boolCode_lt {a : Ordinal.{u}} (ha : IsSuccLimit a) (b : Bool) :
    ZFSet.rank (boolCode b) < a := by
  unfold boolCode
  rw [rank_natCode]
  exact natCast_lt_of_isSuccLimit ha _

/-- An actual rectangular table of Boolean bits. -/
def bitsCode {n k : ℕ} (f : Fin n → Fin k → Bool) : ZFSet.{u} :=
  fnCode fun i => fnCode fun j => boolCode (f i j)

theorem bitsCode_injective {n k : ℕ} : Function.Injective (@bitsCode.{u} n k) := by
  intro f g h
  have hrows := fnCode_injective h
  funext i j
  exact boolCode_injective (congrFun (fnCode_injective (congrFun hrows i)) j)

theorem rank_bitsCode_lt {a : Ordinal.{u}} (ha : IsSuccLimit a) {n k : ℕ}
    (f : Fin n → Fin k → Bool) : ZFSet.rank (bitsCode f) < a :=
  rank_fnCode_lt ha _ fun i => rank_fnCode_lt ha _ fun j => rank_boolCode_lt ha (f i j)

/-- The five finite record tables, encoded as an ordered list of set codes. -/
noncomputable def tablesCode {n k : ℕ}
    (r : TupleRecords.TupleRecord (IndexedGraph.Color IndexedGraph.RankedLabel.{u})
      (Fin n) (Fin k)) : ZFSet.{u} :=
  listCode [fnCode (fun i => colorCode (r.inputColors i)),
    bitsCode r.inputEqual, bitsCode r.inputAdj, bitsCode r.crossEqual, bitsCode r.crossAdj]

theorem tablesCode_injective {n k : ℕ} : Function.Injective (@tablesCode.{u} n k) := by
  intro r s h
  have hl := listCode_injective h
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨hc, he, ha, hce, hca⟩ := hl
  apply TupleRecords.TupleRecord.ext
  · funext i
    exact colorCode_injective (congrFun (fnCode_injective hc) i)
  · exact bitsCode_injective he
  · exact bitsCode_injective ha
  · exact bitsCode_injective hce
  · exact bitsCode_injective hca

theorem rank_tablesCode_lt (v : IndexedGraph.Index) {n k : ℕ}
    (r : TupleRecords.TupleRecord (IndexedGraph.Color IndexedGraph.RankedLabel.{u})
      (Fin n) (Fin k))
    (hr : ∀ i, IndexedGraph.belowColor v (r.inputColors i)) :
    ZFSet.rank (tablesCode r) < IndexedGraph.rankBound v := by
  apply rank_listCode_lt (rankBound_isLimit v)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact rank_fnCode_lt (rankBound_isLimit v) _ fun i => rank_colorCode_lt v _ (hr i)
  · exact rank_bitsCode_lt (rankBound_isLimit v) _
  · exact rank_bitsCode_lt (rankBound_isLimit v) _
  · exact rank_bitsCode_lt (rankBound_isLimit v) _
  · exact rank_bitsCode_lt (rankBound_isLimit v) _

/-- A concrete set code of a record, retaining both natural-number arity tags. -/
noncomputable def recordCode
    (r : TupleRecords.ListRecord (IndexedGraph.Color IndexedGraph.RankedLabel.{u})) : ZFSet.{u} :=
  ZFSet.pair (natCode r.1) (ZFSet.pair (natCode r.2.1) (tablesCode r.2.2))

theorem recordCode_injective : Function.Injective (recordCode.{u}) := by
  rintro ⟨n, k, r⟩ ⟨m, l, s⟩ h
  obtain ⟨hn, hrest⟩ := ZFSet.pair_inj.mp h
  obtain ⟨hk, ht⟩ := ZFSet.pair_inj.mp hrest
  have hnm : n = m := natCode_injective hn
  have hkl : k = l := natCode_injective hk
  subst m
  subst l
  have hrs : r = s := tablesCode_injective ht
  subst s
  rfl

/-- Every record of an input-region list has rank below the input bound.
The support can be any finite list: its colors do not occur in the record. -/
theorem rank_recordCode_of_inputs (v : IndexedGraph.Index)
    (x b : List (IndexedGraph.Vertex IndexedGraph.RankedLabel.{u}))
    (hx : x ∈ TupleRecords.ListsIn (IndexedGraph.U IndexedGraph.RankedLabel v)) :
    ZFSet.rank (recordCode (TupleRecords.listRecord StagedGraph.color StagedGraph.Adj x b)) <
      IndexedGraph.rankBound v := by
  apply rank_pair_lt (rankBound_isLimit v)
  · rw [rank_natCode]
    exact natCast_lt_of_isSuccLimit (rankBound_isLimit v) _
  · apply rank_pair_lt (rankBound_isLimit v)
    · rw [rank_natCode]
      exact natCast_lt_of_isSuccLimit (rankBound_isLimit v) _
    · apply rank_tablesCode_lt v
      intro i
      exact hx (x.get i) (List.get_mem ..)

/-- All the displayed record data are small in the universe of their set codes. -/
instance small_tupleRecord (n k : ℕ) :
    Small.{u} (TupleRecords.TupleRecord (IndexedGraph.Color IndexedGraph.RankedLabel.{u})
      (Fin n) (Fin k)) := by
  let fields : TupleRecords.TupleRecord (IndexedGraph.Color IndexedGraph.RankedLabel.{u})
      (Fin n) (Fin k) →
      ((Fin n → IndexedGraph.Color IndexedGraph.RankedLabel.{u}) ×
        (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) ×
        (Fin n → Fin k → Bool) × (Fin n → Fin k → Bool)) :=
    fun r => (r.inputColors, r.inputEqual, r.inputAdj, r.crossEqual, r.crossAdj)
  apply small_of_injective (f := fields)
  intro r s h
  apply TupleRecords.TupleRecord.ext
  · exact congrArg (fun a => a.1) h
  · exact congrArg (fun a => a.2.1) h
  · exact congrArg (fun a => a.2.2.1) h
  · exact congrArg (fun a => a.2.2.2.1) h
  · exact congrArg (fun a => a.2.2.2.2) h

instance small_listRecord :
    Small.{u} (TupleRecords.ListRecord (IndexedGraph.Color IndexedGraph.RankedLabel.{u})) := by
  infer_instance

/-- Every set of records can therefore be collected by `ZFSet.range`. -/
instance small_recordSubset
    (H : Set (TupleRecords.ListRecord (IndexedGraph.Color IndexedGraph.RankedLabel.{u}))) :
    Small.{u} H := by
  infer_instance

/- The smallness statements above follow from the explicit hierarchy, together
with small finite products, finite functions, and the two natural arity tags. -/

end Boffa.RecordRanks
