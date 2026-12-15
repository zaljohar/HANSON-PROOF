import Boffa.BerkeleyWTest

/-! The actual family Eₓ of Lemma 8, collected by a single ground
function. Its evaluation uses the projected generic H_b. -/
namespace Berkeley.WTest
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalSetNameForcing InternalRelationOperations GroundNameMap Symmetric
  GroundPoset Support GenericQuotient ForcingSemantics
variable {M : Type} {E : M → M → Prop}
  (d : System E) {Q : Type} [Preorder Q] (π : Projection (Condition d.S) Q)
  (ι : Q → Condition d.S) (k : M)
  (hk : ∀ p : Condition d.S, ∀ u, Rel E k p.val u ↔ π.active p ∧ u = (ι (π.project p)).val)
  {A : M} {τ : Domain E A → d.A} (z : d.A)

include hk in
theorem active_in_filter : ∃ p ∈ d.G, π.active p := by
  apply d.gen.meets_definable d.zf (.exists_ (relAt 2 1 0))
    (extend k Fin.elim0) π.active _ π.dense
  intro p
  simp only [realize_exists,realize_relAt]
  change π.active p ↔ ∃ y, Rel E k p.val y
  exact ⟨fun h => ⟨_,(hk p _).mpr ⟨h,rfl⟩⟩,fun ⟨_,h⟩ => ((hk p _).mp h).1⟩

/- Every dense requirement coded in W is met by H_b. -/
include hk in
theorem projected_generic (hle : ∀ q r, ι q ≤ ι r ↔ q ≤ r) :
    OrderFilter (π.projected d.G) ∧
    ∀ L, (∀ y, E y L → ∃ q, (ι q).val = y) →
      Dense (fun q => E (ι q).val L) → ∃ q ∈ π.projected d.G, E (ι q).val L := by
  refine ⟨π.projected_filter d.gen.filter (active_in_filter d π ι k hk),?_⟩
  intro L hL hD
  apply π.meets_projected
  let φ : Formula 4 := ((relAt 3 2 1).and
    ((Formula.member 0 4).and (relAt 5 1 0))).exists_.exists_
  apply d.gen.meets_definable d.zf φ (extend k (params2 L d.r)) _ _ (π.lift_dense hD)
  intro p
  simp only [φ,realize_exists,realize_and,realize_relAt,Realize]
  change _ ↔ ∃ u y, Rel E k p.val u ∧ E y L ∧ Rel E d.r u y
  constructor
  · rintro ⟨hp,q,hq,le⟩
    exact ⟨_,_,(hk p _).mpr ⟨hp,rfl⟩,hq,(d.order _ _).mpr ((hle _ _).mpr le)⟩
  · rintro ⟨u,y,hpu,hy,huy⟩
    obtain ⟨hp,rfl⟩ := (hk p u).mp hpu
    obtain ⟨q,rfl⟩ := hL y hy
    exact ⟨hp,q,hy,(hle _ _).mp ((d.order _ _).mp huy)⟩

/-- Slots q,x,P,r,f,z,π before binding p and the code for the name of x. -/
def positiveFormula : Formula 7 :=
  ((Formula.member 1 4).and ((relAt 8 1 2).and
    ((relAt 6 3 0).and (InternalSetNameForcing.memberAt 1 0 7 4 5)))).exists_.exists_

include hk in
theorem positives_in_ground (hτ : DefinableNames d.code τ) :
    ∃ f, IsFunction E f A (power d.zf d.S.carrier) ∧
      ∀ (x : Domain E A) L, Rel E f x.val L → ∀ y,
        E y L ↔ ∃ p : Condition d.S, π.active p ∧
          y = (ι (π.project p)).val ∧ d.restricted.member p (τ x) z := by
  obtain ⟨u,hu⟩ := d.name_table hτ
  let e := extend d.S.carrier (extend d.r (extend u (params2 (d.code z) k)))
  obtain ⟨f,hf,hr⟩ := coded_traces d.zf positiveFormula e d.S.carrier A
  refine ⟨f,hf,?_⟩
  intro x L hL y
  rw [hr _ _ hL y]
  simp only [positiveFormula,realize_exists,realize_and,Realize,realize_relAt,realize_memberAt]
  change (E y d.S.carrier ∧ ∃ p v, E p d.S.carrier ∧ Rel E k p y ∧ Rel E u x.val v ∧
    Member E d.S.carrier d.r p v (d.code z)) ↔ _
  have read (p : Condition d.S) : d.restricted.member p (τ x) z ↔
      Member E d.S.carrier d.r p.val (d.code (τ x)) (d.code z) :=
    atomic_member_iff d.zf d.S d.r d.order p (τ x).val z.val
  constructor
  · rintro ⟨_,p,v,hp,hpy,hv,h⟩
    obtain ⟨ha,he⟩ := (hk ⟨p,hp⟩ _).mp hpy
    rw [(hu x _).mp hv] at h
    exact ⟨⟨p,hp⟩,ha,he,(read _).mpr h⟩
  · rintro ⟨p,hp,rfl,h⟩
    exact ⟨(ι _).property,_,_,p.property,(hk p _).mpr ⟨hp,rfl⟩,(hu x _).mpr rfl,(read p).mp h⟩

include hk in
theorem read_positives (hι : Function.Injective ι)
    (self : ∀ q, Rel E k (ι q).val (ι q).val)
    (hτ : DefinableNames d.code τ) (move : π.CanMove d.restricted τ z id) :
    ∃ f, IsFunction E f A (power d.zf d.S.carrier) ∧
      ∀ (x : Domain E A) L, Rel E f x.val L →
        (∀ q, π.test d.restricted τ z q x ↔ E (ι q).val L) ∧
        (d.R (d.cl (τ x)) (d.cl z) ↔ ∃ q ∈ π.projected d.G, E (ι q).val L) := by
  obtain ⟨f,hf,h⟩ := positives_in_ground d π ι k hk z hτ
  refine ⟨f,hf,?_⟩
  intro x L hl
  have pos (q) : E (ι q).val L ↔ q ∈ π.positives d.restricted τ z x := by
    rw [h x L hl]
    constructor
    · rintro ⟨p,hp,eq,hm⟩
      exact ⟨p,hp,hι (Subtype.ext eq.symm),hm⟩
    · rintro ⟨p,hp,rfl,hm⟩
      exact ⟨p,hp,rfl,hm⟩
  constructor
  · intro q
    rw [pos]
    constructor
    · intro t
      obtain ⟨hp,eq⟩ := (hk (ι q) _).mp (self q)
      have e := hι (Subtype.ext eq.symm)
      exact ⟨ι q,hp,e,t _ hp (le_of_eq e)⟩
    · rintro ⟨p,hp,rfl,hm⟩
      exact π.transport move hp hm
  · have he := π.projected_characterization move d.gen.filter
      (active_in_filter d π ι k hk) x
    exact he.trans (exists_congr fun q => and_congr Iff.rfl (pos q).symm)

def lookup : Formula 4 :=
  ((orderedPairAt 1 4 2).and ((relAt 5 3 0).and (.member 1 0))).exists_.exists_

include hk in
theorem from_positives (hι : Function.Injective ι)
    (self : ∀ q, Rel E k (ι q).val (ι q).val)
    (hτ : DefinableNames d.code τ) (move : π.CanMove d.restricted τ z id) (a : M) :
    ∃ (n : ℕ) (φ : Formula (n+2)) (e : Fin n → M),
      ∀ t T (q : Q), (ι q).val = orderedPair d.zf a (orderedPair d.zf t T) →
        ∀ x : Domain E A, π.test d.restricted τ z q x ↔
          Realize E φ (extend (orderedPair d.zf t T) (extend x.val e)) := by
  obtain ⟨f,hf,read⟩ := read_positives d π ι k hk z hι self hτ move
  refine ⟨2,lookup,params2 a f,?_⟩
  intro t T q he x
  obtain ⟨L,hL⟩ := hf.2 x.val x.property
  rw [(read x L hL).1]
  simp only [lookup,realize_exists,realize_and,realize_relAt,realize_orderedPairAt,
    isOrderedPair_iff d.zf,Realize]
  change _ ↔ ∃ y Z, y = orderedPair d.zf a (orderedPair d.zf t T) ∧ Rel E f x.val Z ∧ E y Z
  rw [← he]
  constructor
  · exact fun h => ⟨_,L,rfl,hL,h⟩
  · rintro ⟨y,Z,rfl,hZ,h⟩
    rwa [hf.1.2 _ _ _ hL hZ]

end Berkeley.WTest
