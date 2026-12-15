import Boffa.InternalFormulaCodes
import Boffa.InternalUnboundedFunctions

/-!
# A fixed whole-graph decoder for old literals and row references

An entry is an actual ordered pair of a standard tag and one payload.
Tag zero, with empty payload, denotes A; tag one denotes its payload;
tag two reads the indicated position of an actual row tuple. The whole
decoded graph is uniquely specified by one fixed formula with parameters
A, the actual code table, and the actual row table.
-/

namespace Boffa.InternalSeedTableDecoding

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFormulaCodes InternalOmega InternalUnboundedFunctions

universe u
variable {M : Type u} {E : M → M → Prop}

def Tagged (E : M → M → Prop) (k : ℕ) (d x : M) : Prop :=
  ∃ t : M, Numeral E k t ∧ IsOrderedPair E d t x

/-- Slots `[entry,payload]`. The tag is a fixed standard numeral. -/
def taggedFormula (k : ℕ) : Formula 2 :=
  ((numeralAt k 0).and (orderedPairAt 1 0 2)).exists_

@[simp] theorem realize_taggedFormula (E : M → M → Prop) (k : ℕ) (env : Fin 2 → M) :
    Realize E (taggedFormula k) env ↔ Tagged E k (env 0) (env 1) := by
  simp only [taggedFormula, realize_exists, realize_and, realize_numeralAt,
    realize_orderedPairAt, Tagged]
  rfl

def taggedAt {n : ℕ} (k : ℕ) (d x : Fin n) : Formula n :=
  (taggedFormula k).rename (binaryVars d x)

@[simp] theorem realize_taggedAt (E : M → M → Prop) {n : ℕ}
    (k : ℕ) (d x : Fin n) (env : Fin n → M) :
    Realize E (taggedAt k d x) env ↔ Tagged E k (env d) (env x) := by
  simp only [taggedAt, realize_rename, realize_taggedFormula]
  rfl

noncomputable def tagged (hZF : ZFModel E) (k : ℕ) (x : M) : M :=
  orderedPair hZF (numeral hZF k) x

theorem tagged_iff_eq (hZF : ZFModel E) (k : ℕ) (d x : M) :
    Tagged E k d x ↔ d = tagged hZF k x := by
  simp only [Tagged, numeral_iff_eq hZF, isOrderedPair_iff hZF]
  constructor
  · rintro ⟨t, rfl, hd⟩
    exact hd
  · intro hd
    exact ⟨numeral hZF k, rfl, hd⟩

theorem tagged_spec (hZF : ZFModel E) (k : ℕ) (x : M) :
    Tagged E k (tagged hZF k x) x := (tagged_iff_eq hZF k _ x).mpr rfl

theorem tagged_injective (hZF : ZFModel E) {k l : ℕ} {d x y : M}
    (hx : Tagged E k d x) (hy : Tagged E l d y) : k = l ∧ x = y := by
  have hp := (orderedPair_eq_iff hZF (numeral hZF k) x (numeral hZF l) y).mp
    (((tagged_iff_eq hZF k d x).mp hx).symm.trans
      ((tagged_iff_eq hZF l d y).mp hy))
  exact ⟨numeral_injective hZF hp.1, hp.2⟩

def AEntry (E : M → M → Prop) (d : M) : Prop :=
  ∃ e : M, IsEmpty E e ∧ Tagged E 0 d e

def aEntryFormula : Formula 1 :=
  ((emptyAt 0).and (taggedAt 0 1 0)).exists_

@[simp] theorem realize_aEntryFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E aEntryFormula env ↔ AEntry E (env 0) := by
  simp only [aEntryFormula, realize_exists, realize_and, realize_emptyAt,
    realize_taggedAt, AEntry]
  rfl

def aEntryAt {n : ℕ} (d : Fin n) : Formula n :=
  aEntryFormula.rename (unaryVars d)

@[simp] theorem realize_aEntryAt (E : M → M → Prop) {n : ℕ}
    (d : Fin n) (env : Fin n → M) :
    Realize E (aEntryAt d) env ↔ AEntry E (env d) := by
  simp only [aEntryAt, realize_rename, realize_aEntryFormula]
  rfl

theorem aEntry_iff_eq (hZF : ZFModel E) (d : M) :
    AEntry E d ↔ d = tagged hZF 0 (empty hZF) := by
  constructor
  · rintro ⟨e, he, hd⟩
    have heq := empty_unique hZF he
    subst e
    exact (tagged_iff_eq hZF 0 d _).mp hd
  · intro hd
    exact ⟨empty hZF, fun x => mem_empty hZF x,
      (tagged_iff_eq hZF 0 d _).mpr hd⟩

def EntryValue (E : M → M → Prop) (A s d x : M) : Prop :=
  (AEntry E d ∧ x = A) ∨ Tagged E 1 d x ∨
    ∃ i : M, Tagged E 2 d i ∧ Rel E s i x

/-- Slots `[A,rows,entry,value]`. -/
def entryValueFormula : Formula 4 :=
  ((aEntryAt 2).and (Formula.equal 3 0)).or
    ((taggedAt 1 2 3).or (((taggedAt 2 3 0).and (relAt 2 0 4)).exists_))

@[simp] theorem realize_entryValueFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E entryValueFormula env ↔ EntryValue E (env 0) (env 1) (env 2) (env 3) := by
  simp only [entryValueFormula, realize_or, realize_and, realize_aEntryAt,
    realize_taggedAt, realize_exists, realize_relAt, Realize, EntryValue]
  rfl

def entryValueAt {n : ℕ} (A s d x : Fin n) : Formula n :=
  entryValueFormula.rename (fourVars A s d x)

@[simp] theorem realize_entryValueAt (E : M → M → Prop) {n : ℕ}
    (A s d x : Fin n) (env : Fin n → M) :
    Realize E (entryValueAt A s d x) env ↔ EntryValue E (env A) (env s) (env d) (env x) := by
  simp only [entryValueAt, realize_rename, realize_entryValueFormula]
  rfl

theorem entryValue_unique (hZF : ZFModel E) {A s d x y : M}
    (hs : IsFunctional E s) (hx : EntryValue E A s d x) (hy : EntryValue E A s d y) :
    x = y := by
  rcases hx with ⟨⟨e, _, hd⟩, rfl⟩ | hd | ⟨i, hd, hix⟩
  · rcases hy with ⟨_, rfl⟩ | hd' | ⟨j, hd', _⟩
    · rfl
    · have h := (tagged_injective hZF hd hd').1
      cases h
    · have h := (tagged_injective hZF hd hd').1
      cases h
  · rcases hy with ⟨⟨e, _, hd'⟩, _⟩ | hd' | ⟨j, hd', _⟩
    · have h := (tagged_injective hZF hd hd').1
      cases h
    · exact (tagged_injective hZF hd hd').2
    · have h := (tagged_injective hZF hd hd').1
      cases h
  · rcases hy with ⟨⟨e, _, hd'⟩, _⟩ | hd' | ⟨j, hd', hjy⟩
    · have h := (tagged_injective hZF hd hd').1
      cases h
    · have h := (tagged_injective hZF hd hd').1
      cases h
    · have hij := (tagged_injective hZF hd hd').2
      subst j
      exact hs i x y hix hjy

/-- The exact whole output graph, with no domain or old-data parameter. -/
def Decode (E : M → M → Prop) (A c s v : M) : Prop :=
  ∀ z : M, E z v ↔ ∃ i d x : M,
    Rel E c i d ∧ EntryValue E A s d x ∧ IsOrderedPair E z i x

/-- Slots `[A,codes,rows,output]`. -/
def decodeFormula : Formula 4 :=
  .all ((Formula.member 0 4).iff
    (((relAt 5 2 1).and ((entryValueAt 4 6 1 0).and
      (orderedPairAt 3 2 0))).exists_.exists_.exists_))

@[simp] theorem realize_decodeFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E decodeFormula env ↔ Decode E (env 0) (env 1) (env 2) (env 3) := by
  simp only [decodeFormula, Realize, realize_iff, realize_exists, realize_and,
    realize_relAt, realize_entryValueAt, realize_orderedPairAt, Decode]
  rfl

def decodeAt {n : ℕ} (A c s v : Fin n) : Formula n :=
  decodeFormula.rename (fourVars A c s v)

@[simp] theorem realize_decodeAt (E : M → M → Prop) {n : ℕ}
    (A c s v : Fin n) (env : Fin n → M) :
    Realize E (decodeAt A c s v) env ↔ Decode E (env A) (env c) (env s) (env v) := by
  simp only [decodeAt, realize_rename, realize_decodeFormula]
  rfl

theorem decode_unique (hZF : ZFModel E) {A c s v w : M}
    (hv : Decode E A c s v) (hw : Decode E A c s w) : v = w :=
  hZF.extensionality v w (fun z => (hv z).trans (hw z).symm)

theorem rel_decode (hZF : ZFModel E) {A c s v : M} (hv : Decode E A c s v) (i x : M) :
    Rel E v i x ↔ ∃ d : M, Rel E c i d ∧ EntryValue E A s d x := by
  rw [rel_iff_mem_orderedPair hZF, hv]
  constructor
  · rintro ⟨j, d, y, hjd, hdy, hp⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF i x j y).mp
      ((isOrderedPair_iff hZF _ j y).mp hp)
    exact ⟨d, hjd, hdy⟩
  · rintro ⟨d, hid, hdx⟩
    exact ⟨i, d, x, hid, hdx, (isOrderedPair_iff hZF _ i x).mpr rfl⟩

theorem decode_of_rel (hZF : ZFModel E) {A c s v m : M}
    (hv : IsRelationOn E v m)
    (hrel : ∀ i x : M, Rel E v i x ↔ ∃ d : M, Rel E c i d ∧ EntryValue E A s d x) :
    Decode E A c s v := by
  intro z
  constructor
  · intro hz
    obtain ⟨i, _, x, hp⟩ := hv z hz
    obtain ⟨d, hid, hdx⟩ := (hrel i x).mp ⟨z, hp, hz⟩
    exact ⟨i, d, x, hid, hdx, hp⟩
  · rintro ⟨i, d, x, hid, hdx, hp⟩
    have hx := (rel_iff_mem_orderedPair hZF v i x).mp ((hrel i x).mpr ⟨d, hid, hdx⟩)
    exact ((isOrderedPair_iff hZF z i x).mp hp).symm ▸ hx

theorem decode_iso {N : Type u} {F : N → N → Prop}
    (f : MembershipIso E F) (A c s v : M) :
    Decode F (f.toEquiv A) (f.toEquiv c) (f.toEquiv s) (f.toEquiv v) ↔
      Decode E A c s v := by
  have h := realize_iso f decodeFormula (extend A (extend c (extend s (extend v Fin.elim0))))
  exact (realize_decodeFormula F _).symm.trans (h.trans (realize_decodeFormula E _))

end Boffa.InternalSeedTableDecoding
