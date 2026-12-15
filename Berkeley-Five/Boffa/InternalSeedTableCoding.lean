import Boffa.InternalSeedTableDecoding
import Boffa.InternalTermRecoding

/-!
# Actual finite seed tables coded by old literals and an actual row tuple

The source table may contain A, old literals from O, or rows. A fixed
priority rule first recognizes A, then old literals, then rows. Its code
table takes values in an actual product of three tags with O union omega.
When rows exist, a second fixed formula builds a row table on the same
entire internal domain, using one row as the unused-position default.
When there are no rows, the row table is empty and no row-reference entry
is needed. All graph constructions use fixed-formula Replacement.
-/

namespace Boffa.InternalSeedTableCoding

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFormulaCodes InternalOmega InternalFiniteSequences InternalUnboundedFunctions
  InternalSeedTableDecoding InternalTermRecoding

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def tags (hZF : ZFModel E) : M :=
  insert hZF (numeral hZF 0) (pair hZF (numeral hZF 1) (numeral hZF 2))

theorem mem_tags (hZF : ZFModel E) (t : M) :
    E t (tags hZF) ↔ t = numeral hZF 0 ∨ t = numeral hZF 1 ∨ t = numeral hZF 2 := by
  simp only [tags, mem_insert, mem_pair]

noncomputable def codeSpace (hZF : ZFModel E) (O : M) : M :=
  product hZF (tags hZF) (binaryUnion hZF O (omega hZF))

theorem tagged_mem_codeSpace (hZF : ZFModel E) {O x : M} {k : ℕ}
    (hk : k = 0 ∨ k = 1 ∨ k = 2) (hx : E x O ∨ E x (omega hZF)) :
    E (tagged hZF k x) (codeSpace hZF O) := by
  apply (mem_product hZF _ _ _).mpr
  refine ⟨numeral hZF k, ?_, x, (mem_binaryUnion hZF x O _).mpr hx, rfl⟩
  apply (mem_tags hZF _).mpr
  rcases hk with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def CodeEntry (E : M → M → Prop) (A O i x d : M) : Prop :=
  (x = A ∧ AEntry E d) ∨
  (x ≠ A ∧ E x O ∧ Tagged E 1 d x) ∨
  (x ≠ A ∧ ¬ E x O ∧ Tagged E 2 d i)

/-- Slots `[A,old,index,value,entry]`. -/
def codeEntryFormula : Formula 5 :=
  ((Formula.equal 3 0).and (aEntryAt 4)).or
    ((((Formula.equal 3 0).neg).and ((Formula.member 3 1).and (taggedAt 1 4 3))).or
      (((Formula.equal 3 0).neg).and (((Formula.member 3 1).neg).and (taggedAt 2 4 2))))

@[simp] theorem realize_codeEntryFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E codeEntryFormula env ↔
      CodeEntry E (env 0) (env 1) (env 2) (env 3) (env 4) := by
  simp only [codeEntryFormula, realize_or, realize_and, realize_aEntryAt,
    realize_taggedAt, realize_neg, Realize, CodeEntry]

def codeEntryAt {n : ℕ} (A O i x d : Fin n) : Formula n :=
  codeEntryFormula.rename (Fin.cases A (fourVars O i x d))

@[simp] theorem realize_codeEntryAt (E : M → M → Prop) {n : ℕ}
    (A O i x d : Fin n) (env : Fin n → M) :
    Realize E (codeEntryAt A O i x d) env ↔
      CodeEntry E (env A) (env O) (env i) (env x) (env d) := by
  simp only [codeEntryAt, realize_rename, realize_codeEntryFormula]
  rfl

theorem codeEntry_unique (hZF : ZFModel E) {A O i x c d : M}
    (hc : CodeEntry E A O i x c) (hd : CodeEntry E A O i x d) : c = d := by
  rcases hc with ⟨rfl, hc⟩ | ⟨hxA, hxO, hc⟩ | ⟨hxA, hxO, hc⟩
  · rcases hd with ⟨_, hd⟩ | ⟨hA, _, _⟩ | ⟨hA, _, _⟩
    · exact ((aEntry_iff_eq hZF c).mp hc).trans ((aEntry_iff_eq hZF d).mp hd).symm
    · exact False.elim (hA rfl)
    · exact False.elim (hA rfl)
  · rcases hd with ⟨hA, _⟩ | ⟨_, _, hd⟩ | ⟨_, hO, _⟩
    · exact False.elim (hxA hA)
    · exact ((tagged_iff_eq hZF 1 c x).mp hc).trans ((tagged_iff_eq hZF 1 d x).mp hd).symm
    · exact False.elim (hO hxO)
  · rcases hd with ⟨hA, _⟩ | ⟨_, hO, _⟩ | ⟨_, _, hd⟩
    · exact False.elim (hxA hA)
    · exact False.elim (hxO hO)
    · exact ((tagged_iff_eq hZF 2 c i).mp hc).trans ((tagged_iff_eq hZF 2 d i).mp hd).symm

theorem exists_codeEntry (hZF : ZFModel E) (A O i x : M) :
    ∃ d : M, CodeEntry E A O i x d := by
  classical
  by_cases hxA : x = A
  · exact ⟨tagged hZF 0 (empty hZF), Or.inl ⟨hxA, (aEntry_iff_eq hZF _).mpr rfl⟩⟩
  · by_cases hxO : E x O
    · exact ⟨tagged hZF 1 x, Or.inr (Or.inl ⟨hxA, hxO, tagged_spec hZF 1 x⟩)⟩
    · exact ⟨tagged hZF 2 i, Or.inr (Or.inr ⟨hxA, hxO, tagged_spec hZF 2 i⟩)⟩

theorem codeEntry_mem (hZF : ZFModel E) {A O i x d : M}
    (hi : E i (omega hZF)) (hd : CodeEntry E A O i x d) : E d (codeSpace hZF O) := by
  rcases hd with ⟨_, hd⟩ | ⟨_, hxO, hd⟩ | ⟨_, _, hd⟩
  · rw [(aEntry_iff_eq hZF d).mp hd]
    exact tagged_mem_codeSpace hZF (Or.inl rfl) (Or.inr (empty_mem_omega hZF))
  · rw [(tagged_iff_eq hZF 1 d x).mp hd]
    exact tagged_mem_codeSpace hZF (Or.inr (Or.inl rfl)) (Or.inl hxO)
  · rw [(tagged_iff_eq hZF 2 d i).mp hd]
    exact tagged_mem_codeSpace hZF (Or.inr (Or.inr rfl)) (Or.inr hi)

theorem codeEntry_decodes {A O s i x d : M} (hd : CodeEntry E A O i x d)
    (hrow : x ≠ A → ¬ E x O → Rel E s i x) : EntryValue E A s d x := by
  rcases hd with ⟨hxA, hd⟩ | ⟨_, _, hd⟩ | ⟨hxA, hxO, hd⟩
  · exact Or.inl ⟨hd, hxA⟩
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr ⟨i, hd, hrow hxA hxO⟩)

/-- Replacement slots `[index,entry,source,A,old]`. -/
def codeRelationFormula : Formula 5 :=
  ((relAt 3 1 0).and (codeEntryAt 4 5 1 0 2)).exists_

@[simp] theorem realize_codeRelationFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E codeRelationFormula env ↔ ∃ x : M,
      Rel E (env 2) (env 0) x ∧ CodeEntry E (env 3) (env 4) (env 0) x (env 1) := by
  simp only [codeRelationFormula, realize_exists, realize_and,
    realize_relAt, realize_codeEntryAt]
  rfl

/-- The entire actual code table has a bound independent of the row values. -/
theorem exists_code_table (hZF : ZFModel E) (A O : M) {v m : M}
    (hm : IsNatural E m) (hv : IsFunctionOn E v m) :
    ∃ c : M, IsFunction E c m (codeSpace hZF O) ∧
      ∀ i d : M, Rel E c i d ↔ ∃ x : M, Rel E v i x ∧ CodeEntry E A O i x d := by
  let params : Fin 3 → M := extend v (extend A (extend O Fin.elim0))
  have htotal : ∀ i : M, E i m → ∃! d : M,
      Realize E codeRelationFormula (extend i (extend d params)) := by
    intro i hi
    obtain ⟨x, hix⟩ := hv.2.2 i hi
    obtain ⟨d, hd⟩ := exists_codeEntry hZF A O i x
    refine ⟨d, (realize_codeRelationFormula E _).mpr ⟨x, hix, hd⟩, ?_⟩
    intro d' hd'
    obtain ⟨y, hiy, hd'⟩ := (realize_codeRelationFormula E _).mp hd'
    have hyx := hv.2.1 i y x hiy hix
    subst y
    exact codeEntry_unique hZF hd' hd
  obtain ⟨c, hc, hcRel⟩ := exists_functionGraph hZF codeRelationFormula params m htotal
  have hrel : ∀ i d : M, Rel E c i d ↔
      ∃ x : M, Rel E v i x ∧ CodeEntry E A O i x d := by
    intro i d
    rw [hcRel i d, realize_codeRelationFormula]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨functionOn_typed hZF hv h.choose_spec.1, h⟩
  refine ⟨c, ⟨⟨?_, hc.2.1⟩, hc.2.2⟩, hrel⟩
  intro z hz
  obtain ⟨i, hi, d, hp⟩ := hc.1 z hz
  obtain ⟨x, _, hd⟩ := (hrel i d).mp ⟨z, hp, hz⟩
  exact ⟨i, hi, d, codeEntry_mem hZF
    (omega_transitive hZF m ((mem_omega hZF m).mpr hm) i hi) hd, hp⟩

def RowValue (E : M → M → Prop) (A O r0 x y : M) : Prop :=
  (x ≠ A ∧ ¬ E x O ∧ y = x) ∨ ((x = A ∨ E x O) ∧ y = r0)

/-- Slots `[A,old,default,value,row]`. -/
def rowValueFormula : Formula 5 :=
  (((Formula.equal 3 0).neg).and
    (((Formula.member 3 1).neg).and (Formula.equal 4 3))).or
      (((Formula.equal 3 0).or (Formula.member 3 1)).and (Formula.equal 4 2))

@[simp] theorem realize_rowValueFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E rowValueFormula env ↔ RowValue E (env 0) (env 1) (env 2) (env 3) (env 4) := by
  simp only [rowValueFormula, realize_or, realize_and, realize_neg, Realize, RowValue]

def rowValueAt {n : ℕ} (A O r0 x y : Fin n) : Formula n :=
  rowValueFormula.rename (Fin.cases A (fourVars O r0 x y))

@[simp] theorem realize_rowValueAt (E : M → M → Prop) {n : ℕ}
    (A O r0 x y : Fin n) (env : Fin n → M) :
    Realize E (rowValueAt A O r0 x y) env ↔
      RowValue E (env A) (env O) (env r0) (env x) (env y) := by
  simp only [rowValueAt, realize_rename, realize_rowValueFormula]
  rfl

theorem rowValue_unique {A O r0 x y z : M}
    (hy : RowValue E A O r0 x y) (hz : RowValue E A O r0 x z) : y = z := by
  rcases hy with ⟨hxA, hxO, rfl⟩ | ⟨hknown, rfl⟩
  · rcases hz with ⟨_, _, rfl⟩ | ⟨hknown, _⟩
    · rfl
    · exact False.elim (hknown.elim hxA hxO)
  · rcases hz with ⟨hxA, hxO, _⟩ | ⟨_, rfl⟩
    · exact False.elim (hknown.elim hxA hxO)
    · rfl

theorem exists_rowValue (A O r0 x : M) : ∃ y : M, RowValue E A O r0 x y := by
  classical
  by_cases hknown : x = A ∨ E x O
  · exact ⟨r0, Or.inr ⟨hknown, rfl⟩⟩
  · exact ⟨x, Or.inl ⟨fun h => hknown (Or.inl h), fun h => hknown (Or.inr h), rfl⟩⟩

theorem rowValue_mem (hZF : ZFModel E) {A O Rows r0 x y : M}
    (hr0 : E r0 Rows) (hx : E x (insert hZF A (binaryUnion hZF O Rows)))
    (hy : RowValue E A O r0 x y) : E y Rows := by
  rcases hy with ⟨hxA, hxO, hxy⟩ | ⟨_, hxy⟩
  · subst y
    rcases (mem_insert hZF x A _).mp hx with hx | hx
    · exact False.elim (hxA hx)
    · exact ((mem_binaryUnion hZF x O Rows).mp hx).elim
        (fun h => False.elim (hxO h)) (fun h => h)
  · subst y
    exact hr0

/-- Replacement slots `[index,row,source,A,old,default]`. -/
def rowRelationFormula : Formula 6 :=
  ((relAt 3 1 0).and (rowValueAt 4 5 6 0 2)).exists_

@[simp] theorem realize_rowRelationFormula (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E rowRelationFormula env ↔ ∃ x : M,
      Rel E (env 2) (env 0) x ∧ RowValue E (env 3) (env 4) (env 5) x (env 1) := by
  simp only [rowRelationFormula, realize_exists, realize_and, realize_relAt, realize_rowValueAt]
  rfl

/-- Every row-reference branch is read at its actual original position. -/
theorem exists_row_table (hZF : ZFModel E) {A O Rows v m : M}
    (hm : IsNatural E m) (hv : IsFunction E v m (insert hZF A (binaryUnion hZF O Rows))) :
    ∃ s : M, IsFiniteSequence E s Rows ∧
      ∀ i x : M, Rel E v i x → x ≠ A → ¬ E x O → Rel E s i x := by
  classical
  by_cases hrows : ∃ r0 : M, E r0 Rows
  · obtain ⟨r0, hr0⟩ := hrows
    let params : Fin 4 → M := extend v (extend A (extend O (extend r0 Fin.elim0)))
    have htotal : ∀ i : M, E i m → ∃! y : M,
        Realize E rowRelationFormula (extend i (extend y params)) := by
      intro i hi
      obtain ⟨x, hix⟩ := hv.2 i hi
      obtain ⟨y, hy⟩ := exists_rowValue (E := E) A O r0 x
      refine ⟨y, (realize_rowRelationFormula E _).mpr ⟨x, hix, hy⟩, ?_⟩
      intro z hz
      obtain ⟨x', hix', hz⟩ := (realize_rowRelationFormula E _).mp hz
      have heq := hv.1.2 i x' x hix' hix
      subst x'
      exact rowValue_unique hz hy
    obtain ⟨s, hs, hsRel⟩ := exists_functionGraph hZF rowRelationFormula params m htotal
    have hsf : IsFunction E s m Rows := by
      refine ⟨⟨?_, hs.2.1⟩, hs.2.2⟩
      intro z hz
      obtain ⟨i, hi, y, hp⟩ := hs.1 z hz
      obtain ⟨_, hrow⟩ := (hsRel i y).mp ⟨z, hp, hz⟩
      obtain ⟨x, hix, hxy⟩ := (realize_rowRelationFormula E _).mp hrow
      exact ⟨i, hi, y, rowValue_mem hZF hr0 (rel_typed hZF hv.1.1 hix).2 hxy, hp⟩
    refine ⟨s, ⟨m, hm, hsf⟩, ?_⟩
    intro i x hix hxA hxO
    apply (hsRel i x).mpr
    exact ⟨(rel_typed hZF hv.1.1 hix).1,
      (realize_rowRelationFormula E _).mpr ⟨x, hix, Or.inl ⟨hxA, hxO, rfl⟩⟩⟩
  · refine ⟨empty hZF, ⟨empty hZF, (mem_omega hZF _).mp (empty_mem_omega hZF),
      isFunction_empty hZF Rows⟩, ?_⟩
    intro i x hix hxA hxO
    have hx := (rel_typed hZF hv.1.1 hix).2
    rcases (mem_insert hZF x A _).mp hx with hx | hx
    · exact False.elim (hxA hx)
    · rcases (mem_binaryUnion hZF x O Rows).mp hx with hx | hx
      · exact False.elim (hxO hx)
      · exact False.elim (hrows ⟨x, hx⟩)

theorem decode_code_table (hZF : ZFModel E) {A O v m c s : M}
    (hv : IsFunctionOn E v m) (hs : IsFunctional E s)
    (hc : ∀ i d : M, Rel E c i d ↔ ∃ x : M, Rel E v i x ∧ CodeEntry E A O i x d)
    (hrows : ∀ i x : M, Rel E v i x → x ≠ A → ¬ E x O → Rel E s i x) :
    Decode E A c s v := by
  apply decode_of_rel hZF hv.1
  intro i x
  constructor
  · intro hix
    obtain ⟨d, hd⟩ := exists_codeEntry hZF A O i x
    exact ⟨d, (hc i d).mpr ⟨x, hix, hd⟩, codeEntry_decodes hd (hrows i x hix)⟩
  · rintro ⟨d, hid, hdx⟩
    obtain ⟨y, hiy, hd⟩ := (hc i d).mp hid
    have hdy := codeEntry_decodes hd (hrows i y hiy)
    have hxy := entryValue_unique hZF hs hdx hdy
    exact hxy.symm ▸ hiy

/-- The output code target is an actual set built only from O, omega and
three fixed tags. The row tuple is internally finite, including in the
empty-row case. The fixed decoder recovers the whole original table. -/
theorem exists_coding (hZF : ZFModel E) {A O Rows v m : M}
    (hm : IsNatural E m) (hv : IsFunction E v m (insert hZF A (binaryUnion hZF O Rows))) :
    ∃ c s : M, IsFunction E c m (codeSpace hZF O) ∧
      IsFiniteSequence E s Rows ∧ Decode E A c s v := by
  obtain ⟨c, hc, hcRel⟩ := exists_code_table hZF A O hm (functionOn_of_function hv)
  obtain ⟨s, hs, hsRel⟩ := exists_row_table hZF hm hv
  have hsfun : IsFunctional E s := by
    obtain ⟨_, _, hsf⟩ := hs
    exact hsf.1.2
  exact ⟨c, s, hc, hs, decode_code_table hZF (functionOn_of_function hv) hsfun hcRel hsRel⟩

end Boffa.InternalSeedTableCoding
