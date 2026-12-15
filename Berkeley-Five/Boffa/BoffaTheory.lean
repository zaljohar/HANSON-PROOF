import Boffa.RelationalLogic
import Boffa.InternalPowerShift

/-! The first-order expansion uses a binary graph predicate for the external
automorphism. All ZF sentences are imported from the pure membership fragment. -/
namespace Boffa.BoffaTheory

open RelationalLogic
open MembershipLanguage (ZFModel MembershipIso IsPowerset)
open ScottCardinals (Scott ShiftModel)
universe u v
variable {M : Type u} {R : Type v}

def zf (r : R) : Theory R :=
  {p | ∃ q, ZFSentences.Theory q ∧ pure r q = p}

theorem zf_spec {r : R} (D : R → M → M → Prop) (c : ℕ → M) :
    (∀ p ∈ zf r, Holds D c p) ↔ ZFModel (D r) := by
  rw [ZFSentences.models]
  exact ⟨fun h p hp => (pure_spec r c p _).mp (h _ ⟨p,hp,rfl⟩),
    fun h _ ⟨p,hp,he⟩ => he ▸ (pure_spec r c p _).mpr (h p hp)⟩

def zfc : Theory Unit := zf () ∪ {pure () InternalChoice.choiceSentence}

theorem zfc_spec (E : M → M → Prop) (c : ℕ → M) :
    (∀ p ∈ zfc, Holds (fun _ => E) c p) ↔ ZFModel E ∧ InternalChoice.Choice E := by
  rw [← zf_spec (r := ()) (fun _ => E) c,← InternalChoice.realize_choiceSentence E]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp),
      (pure_spec () c InternalChoice.choiceSentence _).mp (h _ (Or.inr rfl))⟩
  · rintro ⟨h,hc⟩ p (hp|hp)
    · exact h _ hp
    · cases hp
      exact (pure_spec () c InternalChoice.choiceSentence _).mpr hc

def edge {n} (r : Bool) (x y : Fin n) : Formula Bool n :=
  .rel r (.inr x) (.inr y)

def equal {n} (x y : Fin n) : Formula Bool n := .eq (.inr x) (.inr y)

def scott {n} (x y : Fin n) : Formula Bool n :=
  pure false (ScottCardinals.scottFormula.rename (InternalFunctionFormulas.binaryVars x y))

def powerset {n} (x y : Fin n) : Formula Bool n :=
  pure false (ScottCardinals.powerFormula.rename (InternalFunctionFormulas.binaryVars x y))

def forward : Sentence Bool :=
  .all (.ex (.and (edge true 1 0) (.all (.imp (edge true 2 0) (equal 0 1)))))

def backward : Sentence Bool :=
  .all (.ex (.and (edge true 0 1) (.all (.imp (edge true 0 2) (equal 0 1)))))

def preserves : Sentence Bool :=
  .all (.all (.all (.all (.imp (edge true 3 1) (.imp (edge true 2 0)
    (.iff (edge false 3 2) (edge false 1 0)))))))

def shiftSentence : Sentence Bool :=
  .ex (.ex (.ex (.ex (.and (scott 3 2) (.and (powerset 3 1)
    (.and (edge true 2 0) (scott 1 0)))))))

def aut : Sentence Bool := forward.and (backward.and (preserves.and shiftSentence))
def theory : Theory Bool := zf false ∪ {aut}

@[simp] theorem constants_aut : constants aut = ∅ := by
  simp [aut,forward,backward,preserves,shiftSentence,scott,powerset,edge,equal,
    Formula.and,Formula.neg,Formula.iff,Formula.ex,constants,termConstants]

def Expansion (D : Bool → M → M → Prop) : Prop :=
  (∀ x, ∃! y, D true x y) ∧ (∀ y, ∃! x, D true x y) ∧
  (∀ x y a b, D true x a → D true y b → (D false x y ↔ D false a b)) ∧
  ∃ x c p d, Scott (D false) x c ∧ IsPowerset (D false) x p ∧
    D true c d ∧ Scott (D false) p d

theorem aut_spec (D : Bool → M → M → Prop) (c : ℕ → M) :
    Holds D c aut ↔ Expansion D := by
  simp only [aut,forward,backward,preserves,shiftSentence,Expansion,realize_and,realize_ex,
    realize_iff,edge,equal,scott,powerset,Realize,pure_spec,
    MembershipLanguage.realize_rename,ScottCardinals.scott_spec,ScottCardinals.power_spec,
    ExistsUnique]
  rfl

def expand (E : M → M → Prop) (j : MembershipIso E E) : Bool → M → M → Prop
  | false => E
  | true => fun x y => j.toEquiv x = y

theorem expansion_of_iso {E : M → M → Prop} {j : MembershipIso E E} (h : ShiftModel E j) :
    Expansion (expand E j) := by
  refine ⟨fun x => ⟨j.toEquiv x,rfl,fun _ h' => h'.symm⟩,?_,?_,?_⟩
  · intro y
    exact ⟨j.toEquiv.symm y,j.toEquiv.apply_symm_apply y,fun x hx =>
      j.toEquiv.injective (hx.trans (j.toEquiv.apply_symm_apply y).symm)⟩
  · intro x y a b ha hb
    change j.toEquiv x = a at ha
    change j.toEquiv y = b at hb
    subst a b
    exact (j.map_mem x y).symm
  · obtain ⟨x,c,p,hx,hp,hj⟩ := h
    exact ⟨x,c,p,j.toEquiv c,hx,hp,rfl,hj⟩

theorem iso_of_expansion {D : Bool → M → M → Prop} (h : Expansion D) :
    ∃ j : MembershipIso (D false) (D false), expand (D false) j = D ∧ ShiftModel (D false) j := by
  classical
  obtain ⟨hf,hb,hm,x,c,p,d,hx,hp,hcd,hd⟩ := h
  let f : M → M := fun x => Classical.choose (hf x)
  have graph (x : M) : D true x (f x) := (Classical.choose_spec (hf x)).1
  have bijective : Function.Bijective f := by
    constructor
    · intro a b hab
      have h' := (Classical.choose_spec (hb (f a))).2
      exact (h' a (graph a)).trans (h' b (hab ▸ graph b)).symm
    · intro y
      obtain ⟨x,hx',_⟩ := hb y
      exact ⟨x,((Classical.choose_spec (hf x)).2 y hx').symm⟩
  let j : MembershipIso (D false) (D false) :=
    ⟨Equiv.ofBijective f bijective,fun a b => (hm a b (f a) (f b) (graph a) (graph b)).symm⟩
  have eq : j.toEquiv c = d := ((Classical.choose_spec (hf c)).2 d hcd).symm
  refine ⟨j,?_,x,c,p,hx,hp,eq.symm ▸ hd⟩
  funext r a b
  cases r
  · rfl
  · apply propext
    change f a = b ↔ D true a b
    exact ⟨fun e => e ▸ graph a,fun hab => ((Classical.choose_spec (hf a)).2 b hab).symm⟩

/-- The expanded theory has exactly the intended membership reducts with a
Scott-cardinal shifting automorphism. -/
theorem models (D : Bool → M → M → Prop) (c : ℕ → M) :
    (∀ p ∈ theory, Holds D c p) ↔
      ZFModel (D false) ∧ ∃ j : MembershipIso (D false) (D false),
        expand (D false) j = D ∧ ShiftModel (D false) j := by
  constructor
  · intro h
    exact ⟨(zf_spec D c).mp (fun p hp => h p (Or.inl hp)),
      iso_of_expansion ((aut_spec D c).mp (h _ (Or.inr rfl)))⟩
  · rintro ⟨hz,j,he,hj⟩ p (hp|hp)
    · exact (zf_spec D c).mpr hz _ hp
    · cases hp
      apply (aut_spec D c).mpr
      rw [← he]
      exact expansion_of_iso hj

end Boffa.BoffaTheory
