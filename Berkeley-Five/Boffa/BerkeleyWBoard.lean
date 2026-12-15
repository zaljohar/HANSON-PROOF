import Boffa.BerkeleyWIncidence
import Boffa.BerkeleyWProtect
import Boffa.BerkeleyWPositive

/-! Lemma 8 and the two ground coding rules on one and the same extension.
A support is enlarged before taking its projection. All permutations used
in the tests act on names, before taking their generic values. -/
namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalDisplacement InternalFiniteSequences InternalUnboundedFunctions
  GroundNameMap Symmetric WCode ForcingSymmetry Support GroundPoset

noncomputable section
variable {M : Type} {E : M → M → Prop} (d : System E) {D I R T X S : M}

/-- The order on exactly the coordinates of b. -/
structure Window (D I R T b : M) where
  P : Type
  [order : Preorder P]
  π : Projection (Condition d.S) P
  presented : ∀ {A}, Subset E A D → ∀ {τ : Domain E A → d.A},
    DefinableNames d.code τ → ∀ z, π.CanMove d.restricted τ z id → Presented d.zf (π.test d.restricted τ z)
  move : ∀ g, Automorphism E I R T g →
    (∀ x i, E (orderedPair d.zf x i) b → Rel E g x x) →
    ∀ p r, π.active p → π.active r → π.project r ≤ π.project p →
      ∃ F ∈ d.group, ∃ C, Lift d I R T F C g ∧ WGroup.Fix E C b ∧
        ∃ t, t ≤ r ∧ t ≤ F.condition p

attribute [instance] Window.order

def Windows (D I R T : M) : Prop := ∀ b, WGroup.Small d.zf I b → (∃ i, E i b) →
  Nonempty (Window d D I R T b)

structure Protected (D I R T : M) (z : d.A) where
  b : M
  c : M
  window : Window d D I R T b
  finite : IsFiniteSequence E c I
  fixes : ∀ g, (∀ n x, Rel E c n x → Rel E g x x) →
    ∀ x i, E (orderedPair d.zf x i) b → Rel E g x x
  support : ∀ F ∈ d.group, ∀ C g, Lift d I R T F C g → WGroup.Fix E C b → F.names z.val = z.val

variable (ac : Action d I R T) (hne : ∃ i, E i I) (w : Windows d D I R T)
  (c : Copies d I R T)

include ac hne w in
theorem choose_protected (z : d.A) : Nonempty (Protected d D I R T z) := by
  obtain ⟨a,ha,hz⟩ := ((d.hereditary z.val).mp z.property).2
  obtain ⟨b,t,hb,hi,hab,ht,hf⟩ := WGroup.protect d.zf hne ((ac.small a).mp ha)
  obtain ⟨v⟩ := w b hb hi
  exact ⟨b,t,v,ht,hf,fun F hF _ _ l he =>
    hz F hF ((l.fixed a ha).mpr (fun i h => he i (hab i h)))⟩

variable {z : d.A} {A B : M} (v : Protected d D I R T z)

theorem Protected.moves {τ : Domain E A → d.A} (u : Domain E A → Domain E A) {g : M}
    (hg : Automorphism E I R T g) (hf : ∀ n x, Rel E v.c n x → Rel E g x x)
    (hτ : ∀ F (hF : F ∈ d.group) C, Lift d I R T F C g →
      ∀ x, (d.perm F hF).names (τ x) = τ (u x)) :
    v.window.π.CanMove d.restricted τ z u := by
  intro p r hp hr hl
  obtain ⟨F,hF,C,l,hb,t,ht,he⟩ := v.window.move g hg (v.fixes g hf) p r hp hr hl
  exact ⟨d.perm F hF,Subtype.ext (v.support F hF C g l hb),hτ F hF C l,t,ht,he⟩

include d in
theorem tuple_vertex {a i x} (ha : IsFiniteSequence E a I) (hx : Rel E a i x) : E x I := by
  obtain ⟨_,_,hf⟩ := ha
  exact (rel_typed d.zf hf.1.1 hx).2

theorem check_moves : v.window.π.CanMove d.restricted (checkPoint d D) z id := by
    obtain ⟨g,hg,fix,_⟩ := WGroup.trivialAut d.zf I R T
    exact v.moves d id hg (fun _ x hx => fix x (tuple_vertex d v.finite hx))
      (fun F hF _ _ x => Subtype.ext (d.fixes_check F hF x.val))

def protectedCheck : Local d (checkPoint d D) z where
  P := v.window.P
  π := v.window.π
  presentation := v.window.presented (fun _ h => h) (checkGraph d D) z (check_moves d v)
  moves := check_moves d v

variable (a : Fiber d I R T A) (b : Fiber d I R T B)

theorem copy_moves : v.window.π.CanMove d.restricted (point d c a) z id := by
    obtain ⟨g,hg,fix,hg'⟩ := WGroup.trivialAut d.zf I R T
    apply v.moves d id hg (fun _ x hx => fix x (tuple_vertex d v.finite hx))
    intro F hF C l x
    exact c.action F hF C g l _ _ _ _ (hg' x.val (a.shape x.val x.property))

def protectedCopy (hA : Subset E A D) : Local d (point d c a) z where
  P := v.window.P
  π := v.window.π
  presentation := v.window.presented hA (c.definable a.shape) z (copy_moves d c v a)
  moves := copy_moves d c v a

include v in
theorem supports_set (Y : M) (hY : Subset E Y A)
    (stable : ∀ u, v.window.π.CanMove d.restricted (point d c a) z u →
      ∀ x, E x.val Y → E (u x).val Y) :
    ∀ g, Automorphism E I R T g → (∀ n x, Rel E v.c n x → Rel E g x x) →
      ∀ x x', E x Y → E x' A → Moves d.zf g x x' → E x' Y := by
  intro g hg fix x x' hx hx' hm
  have image (u : Domain E A) : ∃ t : Domain E A, Moves d.zf g u.val t.val := by
    obtain ⟨y,hy,h⟩ := a.act _ g u.property hg
    exact ⟨⟨y,hy⟩,h⟩
  let u := fun i => Classical.choose (image i)
  have hu (i) : Moves d.zf g i.val (u i).val := Classical.choose_spec (image i)
  have moved : v.window.π.CanMove d.restricted (point d c a) z u :=
    v.moves d u hg fix (fun F hF C l i => c.action F hF C g l _ _ _ _ (hu i))
  let i : Domain E A := ⟨x,hY x hx⟩
  have eq : (u i).val = x' := by
    obtain ⟨B,t,s,e,e',h⟩ := hu i
    obtain ⟨B',t',s',k,k',h'⟩ := hm
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf _ _ _ _).mp (e.symm.trans k)
    have fin {y p} (he : y = orderedPair d.zf B p) (hy : E y A) :
        IsFiniteSequence E p I := by
      obtain ⟨V,r,er,hr⟩ := a.shape _ hy
      exact ((orderedPair_eq_iff d.zf _ _ _ _).mp (er.symm.trans he)).2 ▸ hr
    obtain ⟨_,_,hs⟩ := fin e' (u i).property
    obtain ⟨_,_,hs'⟩ := fin k' hx'
    have es := graph_ext d.zf hs.1.1 hs'.1.1 (fun n y => (h n y).trans (h' n y).symm)
    rw [e',k',es]
  rw [← eq]
  exact stable u moved i hx

include hne w in
theorem make_board (hA : Subset E A D) {u q : M} (r : Rules d.zf I R T A B u q) :
    Nonempty (Board d (d.cl (copiesOf d ac c a)) (d.cl (copiesOf d ac c b))) := by
  obtain ⟨U,hU⟩ := incidence d ac c a b r.encode
  obtain ⟨Q,hQ⟩ := incidence d ac c a b r.decode
  let pv := fun z => Classical.choice (choose_protected d ac hne w z)
  refine ⟨A,point d c a,c.definable a.shape,cover d ac c a,U,Q,?_,
    fun z => protectedCopy d c (pv z) a hA,?_⟩
  · intro y y' hy hy' he
    obtain ⟨i,rfl⟩ := (cover d ac c b _).mp hy
    obtain ⟨j,rfl⟩ := (cover d ac c b _).mp hy'
    have eq : i = j := Subtype.ext (r.separates i.val j.val i.property j.property
      (fun x hx => (hU i ⟨x,hx⟩).symm.trans ((he ⟨x,hx⟩).trans (hU j ⟨x,hx⟩))))
    rw [eq]
  · intro z Y hY stable
    obtain ⟨y,hy,h⟩ := r.covers Y (pv z).c hY (pv z).finite
      (supports_set d c (pv z) a Y hY stable)
    exact ⟨_,(cover d ac c b _).mpr ⟨⟨y,hy⟩,rfl⟩,fun x =>
      (hQ ⟨y,hy⟩ x).trans (h x.val x.property).symm⟩

include hne w c ac in
theorem realize (h : Family d.zf S D I R T X) : Nonempty (Realization d S D) := by
  obtain ⟨Y,hY,spec⟩ := family_in_model d h ac c
  refine ⟨Y,hY,fun z => ⟨protectedCheck d (Classical.choice (choose_protected d ac hne w z))⟩,?_⟩
  intro s t a b hs ht tail ha hb
  obtain ⟨A,hA⟩ := h.fn.2.2 s hs
  obtain ⟨B,hB⟩ := h.fn.2.2 t ht
  rw [(spec _ _ hA _).mp ha,(spec _ _ hB _).mp hb]
  obtain ⟨u,q,r⟩ := h.rules s t A B hA hB tail
  exact make_board d ac hne w c (fiber d h hA) (fiber d h hB) (h.bounded s A hA) r

end
end Berkeley.WNames
