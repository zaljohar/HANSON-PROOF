import Boffa.BerkeleyWMarginalTables

/-! Sections 5–6. The full ground diagram of finite tensors, including
restriction and invariance under coordinate relabeling. -/
namespace Berkeley.WMarginal

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalFreeUltrafilter InternalFunctionUpdates
  InternalFunctionRestrictions InternalRelationOperations InternalHistoryInvariant
  InternalFiniteSets InternalWellOrders InternalInfiniteCardinals Tensor

universe u
variable {M : Type u} {E : M → M → Prop}

open InternalFormulaCodes

/-- Starting from the measure of Lemma 3, obtain the set of all order codes
on nonempty finite subsets of J, their function vector spaces, the iterated
measures, and every restriction map. All indexed families are represented
in the ground model. The marginal identity in Orders applies to arbitrary
internal order embeddings, including isomorphisms. -/
theorem exists_diagram (hz : ZFModel E) (J : M) {κ C D U : M}
    (hC : ∀ f, E f C ↔ IsFunction E f D (numeral hz 3))
    (hu : Derived E hz κ C U) :
    ∃ d : WForce.Diagram hz, Orders hz J d ∧ Properties hz κ d ∧
      ∀ a, E a d.O → Good hz D (d.K a) (d.U a) := by
  have hg := good_seed hz hC hu
  obtain ⟨O,ho⟩ := exists_codes hz J
  change Codes hz J O at ho
  obtain ⟨DC,hd⟩ := coord_table hz ho
  obtain ⟨KC,hk⟩ := vector_table hz ho κ
  obtain ⟨UC,hv⟩ := measure_table hz ho hu hg
  obtain ⟨R,hr⟩ := order_table hz ho
  obtain ⟨F,hf⟩ := projection_table hz hd hk
  let dom := fun p => (unpack hz p).1
  let ord := fun p => (unpack hz p).2
  let K := fun p => vectors hz (dom p) κ
  let V := fun p => selected hz κ U (dom p) (ord p)
  let sub := fun p q => Extends E (dom p) (ord p) (dom q) (ord q)
  let f := fun p q => projection hz (K p) (K q) (dom q)
  have valid (p : M) (hp : E p O) : Valid hz J (dom p) (ord p) := by
    obtain ⟨a,r,rfl,h⟩ := (ho p).mp hp
    unfold dom ord
    rw [unpack_pair hz]
    exact h
  have meas (p : M) (hp : E p O) : Measure hz κ U (dom p) (ord p) (V p) :=
    selected_spec hz hu hg (valid p hp)
  have good (p : M) (hp : E p O) : Good hz D (K p) (V p) ∧ Separates E (dom p) (V p) :=
    (ready hz hu hg (valid p hp).1.1 _ (valid p hp).2.2.2).2 _ (meas p hp)
  have project (p q : M) (hp : E p O) (hq : E q O) (h : sub p q) :
      WForce.Map E (K p) (V p) (K q) (V q) (f p q) :=
    projection_map hz hu hg (valid p hp).1.1 (valid p hp).2.2.2
      (valid q hq).1.1 (valid q hq).2.2.2 (meas _ hp) (meas _ hq) h
  have proj (p q : M) (h : sub p q) (x y : M) :
      Rel E (f p q) x y ↔ E x (K p) ∧ y = restrict hz x (dom q) :=
    projection_spec hz h.1 κ x y
  have iid (p : M) (_ : E p O) (x : M) (hx : E x (K p)) : Rel E (f p p) x x :=
    (proj p p (Extends.refl _ _ _) _ _).mpr
      ⟨hx,(restrict_eq_self hz ((mem_vectors hz _ _ _).mp hx).1.1).symm⟩
  have comp (p q t : M) (_ : E p O) (_ : E q O) (_ : E t O) (h : sub p q) (k : sub q t)
      (x y z : M) (hxy : Rel E (f p q) x y) (hyz : Rel E (f q t) y z) :
      Rel E (f p t) x z := by
    obtain ⟨hx,rfl⟩ := (proj _ _ h _ _).mp hxy
    obtain ⟨_,rfl⟩ := (proj _ _ k _ _).mp hyz
    exact (proj _ _ (Extends.trans h k) _ _).mpr ⟨hx,restrict_restrict_of_subset hz k.1⟩
  let d : WForce.Diagram hz :=
    ⟨O,dom,K,V,f,sub,DC,KC,UC,F,R,hd,hk,hv,hr,fun p q hp hq _ => hf p q hp hq,
      fun p hp => (good _ hp).1.proper,project,fun _ _ => Extends.refl _ _ _,
      fun _ _ _ _ _ _ => Extends.trans,iid,comp⟩
  refine ⟨d,⟨ho,?_,?_,?_⟩,⟨fun _ _ _ => mem_vectors hz _ _ _,?_,
    fun _ _ _ _ h => proj _ _ h⟩,fun _ hp => (good _ hp).1⟩
  · intro a r _
    exact congrArg Prod.fst (unpack_pair hz a r)
  · intro a r b s _ _
    change Extends E (unpack hz _).1 (unpack hz _).2 (unpack hz _).1 (unpack hz _).2 ↔ _
    rw [unpack_pair hz,unpack_pair hz]
  · intro a r b s g ha hb he
    let p := orderedPair hz a r
    let q := orderedPair hz b s
    change Marginal E a b (K p) (K q) g (V p) (V q)
    unfold K V dom ord p q
    rw [unpack_pair hz,unpack_pair hz]
    exact coherent hz hu hg ha.1.1 ha.1.1 r _ b s _ g ha.2.2.2 (selected_spec hz hu hg ha)
      hb.1.1 hb.2.2.2 (selected_spec hz hu hg hb) he
  · intro p hp i j hi hj hij X hX
    obtain ⟨x,hx,t⟩ := (good p hp).2 i j (empty hz) hi hj X hX
    exact ⟨x,hx,fun y hy => (t _ hy).2 hij⟩

/-- The two consequences for the finite block filters used in §5.
The characteristic coloring is coded by either D or its empty subset. -/
theorem countably_complete_ultrafilter (hz : ZFModel E) {D K V : M}
    (hv : Good hz D K V) (hD : Subset E (omega hz) D) :
    Proper E K (fun x => E x V) ∧
    (∀ X, Subset E X K → E X V ∨ ∃ Y, E Y V ∧ Complement E K X Y) ∧
    (∀ f, IsFunction E f (omega hz) V →
      ∃ A, E A V ∧ ∀ n B, Rel E f n B → Subset E A B) := by
  refine ⟨hv.proper,?_,Tensor.complete hz hv hD⟩
  intro X hX
  let φ : Formula 4 := .all (.iff (.member 0 2) (.and (.member 0 3) (.member 1 4)))
  let F := graph hz φ (params2 D X) K (power hz D)
  have spec (x y : M) : Realize E φ (extend x (extend y (params2 D X))) ↔
      ∀ i, E i y ↔ E i D ∧ E x X := by
    simp only [φ,Realize,realize_iff,realize_and]
    rfl
  have hF : IsFunction E F K (power hz D) := by
    apply graph_function hz
    · intro x y z _ _ _ h k
      exact hz.extensionality _ _ fun i =>
        ((spec _ _).mp h i).trans ((spec _ _).mp k i).symm
    intro x _
    by_cases hx : E x X
    · exact ⟨D,(mem_power hz _ _).mpr (fun _ h => h),
        (spec _ _).mpr fun _ => ⟨fun h => ⟨h,hx⟩,And.left⟩⟩
    exact ⟨empty hz,(mem_power hz _ _).mpr (fun _ h => (mem_empty hz _ h).elim),
      (spec _ _).mpr fun _ => ⟨fun h => (mem_empty hz _ h).elim,fun h => (hx h.2).elim⟩⟩
  obtain ⟨c,A,_,hA,h⟩ := hv.homogeneous _ hF
  have he (x : M) (hx : E x A) : E (empty hz) c ↔ E x X :=
    ((spec _ _).mp ((rel_graph hz _ _ _ _ _ _).mp (h x hx)).2.2 (empty hz)).trans
      (and_iff_right (hD _ (empty_mem_omega hz)))
  by_cases hc : E (empty hz) c
  · exact Or.inl (hv.proper.upward _ _ hA (fun x hx => (he x hx).mp hc) hX)
  obtain ⟨Y,hY⟩ := exists_complement hz K X
  have hsub : Subset E A Y := fun x hx => (hY x).mpr
    ⟨hv.proper.typed _ hA _ hx, fun h => hc ((he x hx).mpr h)⟩
  exact Or.inr ⟨Y,hv.proper.upward _ _ hA hsub (fun _ h => ((hY _).mp h).1),hY⟩

end Berkeley.WMarginal
