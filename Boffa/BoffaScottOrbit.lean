import Boffa.BoffaForward

/-! Iterating the automorphism gives a strictly increasing external sequence
of internal Scott cardinals. Cantor's argument uses only pure Separation. -/

namespace Boffa.ScottCardinals

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalCardinals InternalRelationOperations InternalCantorBernstein InternalWellOrdering

universe u
variable {M : Type u} {E : M → M → Prop}

/-- There is an internal injection in one direction and none in the reverse direction. -/
def StrictlySmaller (E : M → M → Prop) (x y : M) : Prop :=
  Injects E x y ∧ ¬ Injects E y x

private theorem injects_trans (hz : ZFModel E) {x y z : M}
    (hxy : Injects E x y) (hyz : Injects E y z) : Injects E x z := by
  obtain ⟨f, hf⟩ := hxy
  obtain ⟨g, hg⟩ := hyz
  exact ⟨_, injection_compose hz hf hg⟩

private theorem strictlySmaller_trans (hz : ZFModel E) {x y z : M}
    (hxy : StrictlySmaller E x y) (hyz : StrictlySmaller E y z) : StrictlySmaller E x z :=
  ⟨injects_trans hz hxy.1 hyz.1, fun hzx => hxy.2 (injects_trans hz hyz.1 hzx)⟩

private theorem singleton_injection (hz : ZFModel E) (x : M) : Injects E x (power hz x) := by
  let φ : Formula 2 := singletonFormula.rename (Fin.cases 1 (fun _ => 0))
  have hφ (a b : M) : Realize E φ (extend a (extend b Fin.elim0)) ↔ IsSingleton E b a := by
    rw [realize_rename, realize_singletonFormula]
    rfl
  refine ⟨_, graph_injection hz φ Fin.elim0 x (power hz x) ?_ ?_ ?_⟩
  · intro a b c _ _ _ hab hac
    exact hz.extensionality _ _ fun z => ((hφ a b).mp hab z).trans (((hφ a c).mp hac z).symm)
  · intro a ha
    have hs := isSingleton_singleton hz a
    exact ⟨singleton hz a, (mem_power hz _ _).mpr (fun z hz' => (hs z).mp hz' ▸ ha),
      (hφ _ _).mpr hs⟩
  · intro a b c _ _ _ hac hbc
    have ha := (hφ a c).mp hac
    have hb := (hφ b c).mp hbc
    exact (hb a).mp ((ha a).mpr rfl)

/-- The diagonal set witnesses Cantor's theorem inside any ZF model. -/
theorem not_equip_power (hz : ZFModel E) (x : M) : ¬ Equip E x (power hz x) := by
  rintro ⟨f, hf⟩
  let φ : Formula 2 := ((relAt 2 1 0).and (Formula.member 1 0).neg).exists_
  have hφ (a : M) :
      Realize E φ (extend a (extend f Fin.elim0)) ↔ ∃ y, Rel E f a y ∧ ¬ E a y := by
    simp only [φ, realize_exists, realize_and, realize_relAt, realize_neg, Realize]
    rfl
  obtain ⟨d, hd⟩ := hz.separation 1 φ (extend f Fin.elim0) x
  have hdp : E d (power hz x) := (mem_power hz _ _).mpr fun a ha => ((hd a).mp ha).1
  obtain ⟨a, had⟩ := hf.2 d hdp
  have hax := (rel_typed hz hf.1.1.1.1 had).1
  have hdiag : E a d ↔ ¬ E a d := by
    constructor
    · intro ha
      obtain ⟨y, hay, hny⟩ := (hφ a).mp ((hd a).mp ha).2
      exact hf.1.1.1.2 a y d hay had ▸ hny
    · intro ha
      exact (hd a).mpr ⟨hax, (hφ a).mpr ⟨d, had, ha⟩⟩
  have ha : ¬ E a d := fun h => hdiag.mp h h
  exact ha (hdiag.mpr ha)

/-- Cantor's strict cardinal comparison, with both injections interpreted internally. -/
theorem strictlySmaller_power (hz : ZFModel E) (x : M) :
    StrictlySmaller E x (power hz x) :=
  ⟨singleton_injection hz x, fun h =>
    not_equip_power hz x (exists_bijection_of_mutual hz (singleton_injection hz x) h)⟩

private theorem equiv_transport (hz : ZFModel E) {x y y' : M}
    (h : StrictlySmaller E x y) (hy : Equip E y y') : StrictlySmaller E x y' := by
  obtain ⟨f, hf⟩ := hy
  exact ⟨injects_trans hz h.1 ⟨f, hf.1⟩, fun hy'x => h.2 (injects_trans hz ⟨f, hf.1⟩ hy'x)⟩

private theorem scott_iso (j : MembershipIso E E) {x c : M} (h : Scott E x c) :
    Scott E (j.toEquiv x) (j.toEquiv c) := by
  have he := (realize_iso j scottFormula (extend x (extend c Fin.elim0))).mpr
    ((scott_spec _).mpr h)
  rw [map_extend, map_extend] at he
  exact (scott_spec _).mp he

/-- One automorphism advances a sequence of sets and their strictly increasing
Scott cardinals. Each next cardinal is the cardinal of the preceding internal power set. -/
theorem exists_strict_scott_orbit (hz : ZFModel E) (j : MembershipIso E E)
    (hshift : ShiftModel E j) :
    ∃ x c : ℕ → M,
      (∀ n, Scott E (x n) (c n) ∧ Scott E (power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n → StrictlySmaller E (x m) (x n) ∧ c m ≠ c n) := by
  obtain ⟨A, k, p, hk, hp, hjk⟩ := hshift
  rw [power_unique hz hp] at hjk
  let x (n : ℕ) : M := Nat.rec (motive := fun _ => M) A (fun _ a => j.toEquiv a) n
  let c (n : ℕ) : M := Nat.rec (motive := fun _ => M) k (fun _ a => j.toEquiv a) n
  have hsc (n : ℕ) : Scott E (x n) (c n) := by
    induction n with
    | zero => exact hk
    | succ n ih => exact scott_iso j ih
  have hpow (n : ℕ) : Scott E (power hz (x n)) (c (n + 1)) := by
    induction n with
    | zero => exact hjk
    | succ n ih =>
      have hs := scott_iso j ih
      have hp' := powerset_iso j (fun z => mem_power hz z (x n))
      rw [power_unique hz hp'] at hs
      exact hs
  have hstep (n : ℕ) : StrictlySmaller E (x n) (x (n + 1)) :=
    equiv_transport hz (strictlySmaller_power hz (x n))
      (equip_of_same_scott hz (hpow n) (hsc (n + 1)))
  have hlt (m n : ℕ) (h : m < n) : StrictlySmaller E (x m) (x n) := by
    induction n with
    | zero => exact (Nat.not_lt_zero m h).elim
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
      · exact strictlySmaller_trans hz (ih h') (hstep n)
      · exact hstep m
  refine ⟨x, c, fun n => ⟨hsc n, hpow n, rfl, rfl⟩, fun m n h => ⟨hlt m n h, ?_⟩⟩
  intro he
  have hs := equip_of_same_scott hz (he ▸ hsc m) (hsc n)
  obtain ⟨f, hf⟩ := symm hz hs
  exact (hlt m n h).2 ⟨f, hf.1⟩


private def inverseIso (j : MembershipIso E E) : MembershipIso E E where
  toEquiv := j.toEquiv.symm
  map_mem a b := by
    have h := j.map_mem (j.toEquiv.symm a) (j.toEquiv.symm b)
    simpa using h.symm

private def natIso (j : MembershipIso E E) : ℕ → MembershipIso E E
  | 0 => ⟨Equiv.refl M, fun _ _ => Iff.rfl⟩
  | n + 1 =>
    let p := natIso j n
    ⟨p.toEquiv.trans j.toEquiv, fun a b =>
      (j.map_mem (p.toEquiv a) (p.toEquiv b)).trans (p.map_mem a b)⟩

private def intIso (j : MembershipIso E E) : ℤ → MembershipIso E E
  | .ofNat n => natIso j n
  | .negSucc n => natIso (inverseIso j) (n + 1)

private theorem intIso_succ (j : MembershipIso E E) (n : ℤ) (a : M) :
    j.toEquiv ((intIso j n).toEquiv a) = (intIso j (n + 1)).toEquiv a := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change j.toEquiv (j.toEquiv.symm a) = a
      exact j.toEquiv.apply_symm_apply a
    | succ k =>
      have h : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [h]
      change j.toEquiv (j.toEquiv.symm ((natIso (inverseIso j) (k + 1)).toEquiv a)) = _
      exact j.toEquiv.apply_symm_apply _

private theorem intIso_commute (j : MembershipIso E E) (n : ℤ) (a : M) :
    (intIso j n).toEquiv (j.toEquiv a) = j.toEquiv ((intIso j n).toEquiv a) := by
  cases n with
  | ofNat n =>
    change (natIso j n).toEquiv (j.toEquiv a) = j.toEquiv ((natIso j n).toEquiv a)
    induction n with
    | zero => rfl
    | succ n ih =>
      change j.toEquiv ((natIso j n).toEquiv (j.toEquiv a)) = _
      rw [ih]
      rfl
  | negSucc n =>
    change (natIso (inverseIso j) (n + 1)).toEquiv (j.toEquiv a) =
      j.toEquiv ((natIso (inverseIso j) (n + 1)).toEquiv a)
    induction n with
    | zero => simp [natIso, inverseIso]
    | succ n ih =>
      change j.toEquiv.symm ((natIso (inverseIso j) (n + 1)).toEquiv (j.toEquiv a)) =
        j.toEquiv (j.toEquiv.symm ((natIso (inverseIso j) (n + 1)).toEquiv a))
      rw [ih, j.toEquiv.symm_apply_apply, j.toEquiv.apply_symm_apply]

/-- The same membership automorphism advances a strict Scott-cardinal orbit
indexed by all external integers. At every step the next cardinal is the
Scott cardinal of the preceding representative's internal power set. -/
theorem exists_bi_infinite_scott_orbit (hz : ZFModel E) (j : MembershipIso E E)
    (hshift : ShiftModel E j) :
    ∃ x c : ℤ → M,
      (∀ n, Scott E (x n) (c n) ∧ Scott E (power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n → StrictlySmaller E (x m) (x n) ∧ c m ≠ c n) := by
  obtain ⟨A, k, p, hk, hp, hjk⟩ := hshift
  rw [power_unique hz hp] at hjk
  let x (n : ℤ) := (intIso j n).toEquiv A
  let c (n : ℤ) := (intIso j n).toEquiv k
  have hsc (n : ℤ) : Scott E (x n) (c n) := scott_iso (intIso j n) hk
  have hpow (n : ℤ) : Scott E (power hz (x n)) (c (n + 1)) := by
    let shift := intIso j n
    have hs := scott_iso shift hjk
    have hps := powerset_iso shift (fun z => mem_power hz z A)
    rw [power_unique hz hps] at hs
    change Scott E (power hz (x n)) ((intIso j n).toEquiv (j.toEquiv k)) at hs
    rw [intIso_commute j n k, intIso_succ j n k] at hs
    exact hs
  have hstep (n : ℤ) : StrictlySmaller E (x n) (x (n + 1)) :=
    equiv_transport hz (strictlySmaller_power hz (x n))
      (equip_of_same_scott hz (hpow n) (hsc (n + 1)))
  have hchain (m : ℤ) (d : ℕ) : StrictlySmaller E (x m) (x (m + (d : ℤ) + 1)) := by
    induction d with
    | zero => simpa using hstep m
    | succ d ih =>
      simpa only [Int.natCast_succ, add_assoc] using
        strictlySmaller_trans hz ih (hstep (m + (d : ℤ) + 1))
  have hlt (m n : ℤ) (h : m < n) : StrictlySmaller E (x m) (x n) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show (n - m).toNat ≠ 0 by omega)
    have he : n = m + (d : ℤ) + 1 := by omega
    rw [he]
    exact hchain m d
  refine ⟨x, c, fun n => ⟨hsc n, hpow n, intIso_succ j n A, intIso_succ j n k⟩,
    fun m n h => ⟨hlt m n h, ?_⟩⟩
  intro he
  have hs := equip_of_same_scott hz (he ▸ hsc m) (hsc n)
  obtain ⟨f, hf⟩ := symm hz hs
  exact (hlt m n h).2 ⟨f, hf.1⟩

end Boffa.ScottCardinals

namespace Boffa.BoffaTheory

open MembershipLanguage (MembershipIso ZFModel)
open InternalSets (power)
open ScottCardinals (Scott StrictlySmaller)

/-- Ordinary ZF consistency suffices for a single countable model with a
strict orbit of Scott cardinals linked by its external automorphism. -/
theorem countable_scott_orbit_of_conZF (h : ConZF) :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E)
      (hz : ZFModel E) (x c : ℕ → M),
      (∀ n, Scott E (x n) (c n) ∧ Scott E (power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n → StrictlySmaller E (x m) (x n) ∧ c m ≠ c n) := by
  obtain ⟨M, hM, E, j, hz, hj⟩ := conBoffa_iff.mp (conBoffa_of_conZF h)
  obtain ⟨x, c, hs, ht⟩ := ScottCardinals.exists_strict_scott_orbit hz j hj
  exact ⟨M, hM, E, j, hz, x, c, hs, ht⟩


/-- Ordinary ZF consistency gives a single countable model and a single
membership automorphism whose strict Scott-cardinal orbit extends in both directions. -/
theorem countable_bi_infinite_scott_orbit_of_conZF (h : ConZF) :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E)
      (hz : ZFModel E) (x c : ℤ → M),
      (∀ n, Scott E (x n) (c n) ∧ Scott E (power hz (x n)) (c (n + 1)) ∧
        j.toEquiv (x n) = x (n + 1) ∧ j.toEquiv (c n) = c (n + 1)) ∧
      (∀ m n, m < n → StrictlySmaller E (x m) (x n) ∧ c m ≠ c n) := by
  obtain ⟨M, hM, E, j, hz, hj⟩ := conBoffa_iff.mp (conBoffa_of_conZF h)
  obtain ⟨x, c, hs, ht⟩ := ScottCardinals.exists_bi_infinite_scott_orbit hz j hj
  exact ⟨M, hM, E, j, hz, x, c, hs, ht⟩

end Boffa.BoffaTheory
