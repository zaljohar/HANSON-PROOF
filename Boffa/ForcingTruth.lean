import Boffa.GenericQuotient

/-!
# Full standard-formula truth in the actual generic quotient

The required genericity consists of meeting the explicit decision and
universal-witness dense sets. Forcing truth is then proved by induction on
the pure membership formula. Equality and membership use the actual quotient
constructed from atomic forcing; quantifiers range over its entire carrier.

No truth theorem is a premise. This remains conditional on the atomic
semantic interface and the displayed genericity requirements. It does not
construct that interface for the manuscript's internal names or establish
their preservation over arbitrary nonstandard ground models.
-/

namespace Boffa.ForcingTruth

open MembershipLanguage ForcingSemantics GenericQuotient

universe u v
variable {P : Type u} {Name : Type v} [Preorder P]

/-- The exact dense requirements used by the structural truth proof. -/
structure Adequate (F : AtomicForcing P Name) (G : Set P) : Prop where
  decision : ∀ {n : ℕ} (a : Formula n) (env : Fin n → Name),
    ∃ p ∈ G, Decision F a env p
  universal : ∀ {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name),
    ∃ p ∈ G, UniversalTest F a env p

/-- A formula is true in the actual quotient exactly when some condition
in the filter forces it. This covers every standard finite formula. -/
theorem truth (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G)
    (hAdeq : Adequate F G) {n : ℕ} (a : Formula n) (env : Fin n → Name) :
    Realize (relation F G hG) a (fun i => nameClass F G hG (env i)) ↔
      ∃ p ∈ G, Forces F p a env := by
  classical
  induction a with
  | falsum =>
      change False ↔ ∃ p ∈ G, False
      simp
  | equal i j =>
      exact nameClass_eq_iff F G hG (env i) (env j)
  | member i j =>
      exact Iff.rfl
  | implies a b iha ihb =>
      constructor
      · intro h
        by_cases ha : Realize (relation F G hG) a (fun i => nameClass F G hG (env i))
        · obtain ⟨p, hp, hpb⟩ := (ihb env).mp (h ha)
          refine ⟨p, hp, ?_⟩
          intro q hqp _
          exact forces_mono F hqp b env hpb
        · obtain ⟨p, hp, hdec⟩ := hAdeq.decision a env
          rcases hdec with hpa | hpneg
          · exact False.elim (ha ((iha env).mpr ⟨p, hp, hpa⟩))
          · refine ⟨p, hp, ?_⟩
            intro q hqp hqa
            exact False.elim (hpneg q hqp hqa)
      · rintro ⟨p, hp, hpimp⟩ ha
        obtain ⟨q, hq, hqa⟩ := (iha env).mp ha
        obtain ⟨r, hr, hrp, hrq⟩ := hG.directed p hp q hq
        exact (ihb env).mpr ⟨r, hr, hpimp r hrp (forces_mono F hrq a env hqa)⟩
  | all a ih =>
      constructor
      · intro hall
        obtain ⟨p, hp, htest⟩ := hAdeq.universal a env
        rcases htest with hpall | ⟨x, hpneg⟩
        · exact ⟨p, hp, hpall⟩
        · have hbody : Realize (relation F G hG) a
              (fun i => nameClass F G hG (extend x env i)) := by
            simpa only [map_extend] using hall (nameClass F G hG x)
          obtain ⟨q, hq, hqa⟩ := (ih (extend x env)).mp hbody
          obtain ⟨r, hr, hrp, hrq⟩ := hG.directed p hp q hq
          exact False.elim (hpneg r hrp (forces_mono F hrq a (extend x env) hqa))
      · rintro ⟨p, hp, hpall⟩ z
        obtain ⟨x, rfl⟩ := nameClass_surjective F G hG z
        have hbody := (ih (extend x env)).mpr ⟨p, hp, hpall x⟩
        simpa only [map_extend] using hbody

/-- Soundness for a particular condition in an adequate filter. -/
theorem sound (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G)
    (hAdeq : Adequate F G) {n : ℕ} (a : Formula n) (env : Fin n → Name)
    {p : P} (hpG : p ∈ G) (hp : Forces F p a env) :
    Realize (relation F G hG) a (fun i => nameClass F G hG (env i)) :=
  (truth F G hG hAdeq a env).mpr ⟨p, hpG, hp⟩

/-- Truth supplies an actual determining condition, uniform over all
adequate comparison filters containing that condition. -/
theorem local_truth (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G)
    (hAdeq : Adequate F G) {n : ℕ} (a : Formula n) (env : Fin n → Name)
    (ha : Realize (relation F G hG) a (fun i => nameClass F G hG (env i))) :
    ∃ p ∈ G, ∀ (H : Set P) (hH : OrderFilter H) (_hHAdeq : Adequate F H), p ∈ H →
      Realize (relation F H hH) a (fun i => nameClass F H hH (env i)) := by
  obtain ⟨p, hpG, hp⟩ := (truth F G hG hAdeq a env).mp ha
  exact ⟨p, hpG, fun H hH hHAdeq hpH => sound F H hH hHAdeq a env hpH hp⟩

/-- Every formula's truth value is locally constant at some condition of
an adequate filter, across all adequate filters containing that condition. -/
theorem local_decision (F : AtomicForcing P Name) (G : Set P) (hG : OrderFilter G)
    (hAdeq : Adequate F G) {n : ℕ} (a : Formula n) (env : Fin n → Name) :
    ∃ p ∈ G, ∀ (H : Set P) (hH : OrderFilter H) (_hHAdeq : Adequate F H), p ∈ H →
      (Realize (relation F H hH) a (fun i => nameClass F H hH (env i)) ↔
        Realize (relation F G hG) a (fun i => nameClass F G hG (env i))) := by
  obtain ⟨p, hpG, hdec⟩ := hAdeq.decision a env
  refine ⟨p, hpG, ?_⟩
  intro H hH hHAdeq hpH
  rcases hdec with hpos | hneg
  · exact ⟨fun _ => sound F G hG hAdeq a env hpG hpos,
      fun _ => sound F H hH hHAdeq a env hpH hpos⟩
  · have hnotG : ¬ Realize (relation F G hG) a
        (fun i => nameClass F G hG (env i)) :=
      (realize_neg a _).mp (sound F G hG hAdeq a.neg env hpG hneg)
    have hnotH : ¬ Realize (relation F H hH) a
        (fun i => nameClass F H hH (env i)) :=
      (realize_neg a _).mp (sound F H hH hHAdeq a.neg env hpH hneg)
    exact ⟨fun h => False.elim (hnotH h), fun h => False.elim (hnotG h)⟩

end Boffa.ForcingTruth
