import Boffa.InternalCheckNames
import Boffa.InternalSetNameForcing

/-!
# Ground check codes are not collapsed by the constructed atomic relation

For a genuine largest condition, equality of check names forced at any
condition implies equality of their ground inputs. The proof uses internal
Foundation for one fixed formula on an actual transitive ground set. This
addresses arbitrary externally ill-founded or nonstandard ground models.
No external induction on ground membership or name ranks is used.
-/

namespace Boffa.InternalCheckEmbedding

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalTransitiveClosure InternalCheckNames InternalSetNames
  InternalSetNameForcing InternalSetNameForcingFormulas GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The internal induction property quantifies over actual condition codes
and actual check codes, using only their fixed first-order definitions. -/
def ReflectsAt (E : M → M → Prop) (P r t D x : M) : Prop :=
  ∀ y : M, E y D → ∀ p : M, E p P → ∀ τ σ : M,
    IsCheck E t x τ → IsCheck E t y σ → Eqv E P r p τ σ → x = y

/-- Slots `[x,D,P,r,t]`. -/
def reflectionFormula : Formula 5 :=
  .all ((Formula.member 0 2).implies
    (.all ((Formula.member 0 4).implies
      (.all (.all ((checkAt 4 1 8).implies ((checkAt 3 0 8).implies
        ((eqvAt 2 1 0 6 7).implies (Formula.equal 4 3)))))))))

@[simp] theorem realize_reflectionFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E reflectionFormula env ↔
      ReflectsAt E (env 2) (env 3) (env 4) (env 1) (env 0) := by
  simp only [reflectionFormula, Realize, realize_checkAt, realize_eqvAt, ReflectsAt]
  rfl

def reflectionParams (D P r t : M) : Fin 4 → M :=
  Fin.cases D (Fin.cases P (Fin.cases r (fun _ => t)))

/-- Symmetry already follows from the proved recursive equality clause. -/
theorem eqv_symmetry (hZF : ZFModel E) {P r p a b : M}
    (h : Eqv E P r p a b) : Eqv E P r p b a := by
  have ht := eqv_typed hZF h
  have heq := eqv_postfixed hZF h
  exact (eqv_iff_rawEquality hZF ht.1 ht.2.2 ht.2.1).mpr ⟨heq.2, heq.1⟩

/-- Reflection on a represented transitive input domain. -/
theorem eqv_check_eq_on (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    {D : M} (hD : Transitive E D) :
    ∀ x : M, E x D → ∀ y : M, E y D → ∀ p : Condition S,
      Eqv E S.carrier r p.val (check hZF t.val x) (check hZF t.val y) → x = y := by
  have hlocal : ∀ x : M, E x D →
      Realize E reflectionFormula
        (extend x (reflectionParams D S.carrier r t.val)) := by
    apply InternalInduction.transitive_bound_induction hZF D
      (fun x y hx hy => hD x hx y hy) reflectionFormula
      (reflectionParams D S.carrier r t.val)
    intro x hx ih
    apply (realize_reflectionFormula E _).mpr
    change ReflectsAt E S.carrier r t.val D x
    intro y hy p hp τ σ hτ hσ heq
    have hτeq := (isCheck_iff_eq hZF t.val x τ).mp hτ
    have hσeq := (isCheck_iff_eq hZF t.val y σ).mp hσ
    subst τ
    subst σ
    let p' : Condition S := ⟨p, hp⟩
    have hpp : Rel E r p p := (horder p' p').mpr le_rfl
    have hpt : Rel E r p t.val := (horder p' t).mpr (htop p')
    have hchildren : ∀ a : M, E a x → ∀ b : M, E b D → ∀ q : Condition S,
        Eqv E S.carrier r q.val (check hZF t.val a) (check hZF t.val b) → a = b := by
      intro a hax b hb q hab
      have hih := (realize_reflectionFormula E _).mp (ih a hax)
      change ReflectsAt E S.carrier r t.val D a at hih
      exact hih b hb q.val q.property _ _
        (isCheck_check hZF t.val a) (isCheck_check hZF t.val b) hab
    have hparts := eqv_postfixed hZF heq
    apply hZF.extensionality
    intro a
    constructor
    · intro hax
      have haocc : Rel E (check hZF t.val x) (check hZF t.val a) t.val :=
        (check_membership_iff hZF t.val x a).mpr hax
      have hamem := hparts.1 (check hZF t.val a) t.val t.property haocc p hp hpp hpt
      obtain ⟨q, hq, _, c, s, _, hcs, _, haqc⟩ := hamem p hp hpp
      obtain ⟨_, b, hby, hbc⟩ := (rel_check hZF t.val y c s).mp hcs
      have hab : Eqv E S.carrier r q (check hZF t.val a) (check hZF t.val b) :=
        hbc.symm ▸ haqc
      have heq := hchildren a hax b (hD y hy b hby) ⟨q, hq⟩ hab
      exact heq.symm ▸ hby
    · intro hay
      have haocc : Rel E (check hZF t.val y) (check hZF t.val a) t.val :=
        (check_membership_iff hZF t.val y a).mpr hay
      have hamem := hparts.2 (check hZF t.val a) t.val t.property haocc p hp hpp hpt
      obtain ⟨q, hq, _, c, s, _, hcs, _, haqc⟩ := hamem p hp hpp
      obtain ⟨_, b, hbx, hbc⟩ := (rel_check hZF t.val x c s).mp hcs
      have hab : Eqv E S.carrier r q (check hZF t.val a) (check hZF t.val b) :=
        hbc.symm ▸ haqc
      have heq := hchildren b hbx a (hD y hy a hay) ⟨q, hq⟩ (eqv_symmetry hZF hab)
      exact heq ▸ hbx
  intro x hx y hy p hxy
  have hh := (realize_reflectionFormula E _).mp (hlocal x hx)
  change ReflectsAt E S.carrier r t.val D x at hh
  exact hh y hy p.val p.property _ _
    (isCheck_check hZF t.val x) (isCheck_check hZF t.val y) hxy

/-- The actual transitive closure of the input pair supplies the bound.
Thus the ground check map is reflected by forced equality globally. -/
theorem eqv_check_eq (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (p : Condition S) (x y : M)
    (h : Eqv E S.carrier r p.val (check hZF t.val x) (check hZF t.val y)) : x = y := by
  let D := transitiveClosure hZF (pair hZF x y)
  have hD : Transitive E D := transitiveClosure_transitive hZF _
  have hxD : E x D := subset_transitiveClosure hZF _ x
    ((mem_pair hZF x x y).mpr (Or.inl rfl))
  have hyD : E y D := subset_transitiveClosure hZF _ y
    ((mem_pair hZF y x y).mpr (Or.inr rfl))
  exact eqv_check_eq_on hZF S r horder t htop hD x hxD y hyD p h

/-- Forced membership of check names can only record genuine membership
in the ground model. -/
theorem member_check_mem (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (p : Condition S) (x y : M)
    (h : InternalSetNameForcing.Member E S.carrier r p.val
      (check hZF t.val x) (check hZF t.val y)) : E x y := by
  obtain ⟨q, hq, _, c, s, _, hcs, _, hxc⟩ := h p.val p.property ((horder p p).mpr le_rfl)
  obtain ⟨_, z, hzy, hzc⟩ := (rel_check hZF t.val y c s).mp hcs
  have hxz : Eqv E S.carrier r q (check hZF t.val x) (check hZF t.val z) :=
    hzc.symm ▸ hxc
  exact (eqv_check_eq hZF S r horder t htop ⟨q, hq⟩ x z hxz).symm ▸ hzy

/-- Forced equality of ground check names is exactly ground equality. -/
theorem eqv_check_iff (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (p : Condition S) (x y : M) :
    Eqv E S.carrier r p.val (check hZF t.val x) (check hZF t.val y) ↔ x = y := by
  constructor
  · exact eqv_check_eq hZF S r horder t htop p x y
  · rintro rfl
    exact InternalSetNameForcing.eqv_refl hZF S r horder p (name hZF t.property x)

/-- Every genuine ground membership is forced for the corresponding check
names at every condition. -/
theorem member_check_iff (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (p : Condition S) (x y : M) :
    InternalSetNameForcing.Member E S.carrier r p.val
      (check hZF t.val x) (check hZF t.val y) ↔ E x y := by
  constructor
  · exact member_check_mem hZF S r horder t htop p x y
  · intro hxy q hq _
    let q' : Condition S := ⟨q, hq⟩
    exact ⟨q, hq, (horder q' q').mpr le_rfl, check hZF t.val x,
      t.val, t.property, (check_membership_iff hZF t.val y x).mpr hxy,
      (horder q' t).mpr (htop q'),
      InternalSetNameForcing.eqv_refl hZF S r horder q' (name hZF t.property x)⟩

theorem atomic_eqv_check_iff (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (p : Condition S) (x y : M) :
    (atomic hZF S r horder).eqv p (name hZF t.property x) (name hZF t.property y) ↔
      x = y :=
  eqv_check_iff hZF S r horder t htop p x y

theorem atomic_member_check_iff (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (p : Condition S) (x y : M) :
    (atomic hZF S r horder).member p (name hZF t.property x) (name hZF t.property y) ↔
      E x y :=
  (atomic_member_iff hZF S r horder p _ _).trans
    (member_check_iff hZF S r horder t htop p x y)

/-- The ground model maps into the actual quotient via its check names. -/
noncomputable def groundMap (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (G : Set (Condition S)) (hG : GenericQuotient.OrderFilter G)
    (x : M) : GenericQuotient.Carrier (atomic hZF S r horder) G hG :=
  GenericQuotient.nameClass (atomic hZF S r horder) G hG (name hZF t.property x)

/-- The constructed quotient does not identify distinct ground objects.
Only the ordinary filter laws are required; genericity is not needed here. -/
theorem groundMap_injective (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : GenericQuotient.OrderFilter G) :
    Function.Injective (groundMap hZF S r horder t G hG) := by
  intro x y hxy
  obtain ⟨p, _, hp⟩ := (GenericQuotient.nameClass_eq_iff
    (atomic hZF S r horder) G hG _ _).mp hxy
  exact (atomic_eqv_check_iff hZF S r horder t htop p x y).mp hp

/-- Membership between ground images is exactly original ground membership. -/
theorem groundMap_member_iff (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : GenericQuotient.OrderFilter G) (x y : M) :
    GenericQuotient.relation (atomic hZF S r horder) G hG
      (groundMap hZF S r horder t G hG x) (groundMap hZF S r horder t G hG y) ↔
      E x y := by
  change GenericQuotient.MemG (atomic hZF S r horder) G
    (name hZF t.property x) (name hZF t.property y) ↔ E x y
  constructor
  · rintro ⟨p, _, hp⟩
    exact (atomic_member_check_iff hZF S r horder t htop p x y).mp hp
  · intro hxy
    obtain ⟨p, hpG⟩ := hG.nonempty
    exact ⟨p, hpG, (atomic_member_check_iff hZF S r horder t htop p x y).mpr hxy⟩

end Boffa.InternalCheckEmbedding
