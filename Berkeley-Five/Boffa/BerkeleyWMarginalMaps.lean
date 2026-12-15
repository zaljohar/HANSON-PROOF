import Boffa.BerkeleyWMarginalCoherence

/-! Internal projection maps between the function spaces. -/
namespace Berkeley.WMarginal

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalFreeUltrafilter InternalFunctionUpdates
  InternalFunctionRestrictions InternalRelationOperations InternalHistoryInvariant
  InternalFiniteSets InternalWellOrders InternalInfiniteCardinals Tensor

universe u
variable {M : Type u} {E : M → M → Prop}

variable (hz : ZFModel E) {a b c r s t κ D C K L U V W X Y Z i j x y f : M}

theorem Extends.refl (E : M → M → Prop) (a r : M) : Extends E a r a r :=
  ⟨fun _ h => h,fun _ _ _ _ => Iff.rfl⟩

theorem Extends.trans (h : Extends E a r b s) (k : Extends E b s c t) : Extends E a r c t :=
  ⟨fun _ hi => h.1 _ (k.1 _ hi),fun i j hi hj =>
    (h.2 i j (k.1 _ hi) (k.1 _ hj)).trans (k.2 i j hi hj)⟩

noncomputable def projection (hz : ZFModel E) (K L b : M) : M :=
  graph hz (restrictionAt 1 0 2) (fun _ : Fin 1 => b) K L

theorem rel_projection (K L b x y : M) :
    Rel E (projection hz K L b) x y ↔ E x K ∧ E y L ∧ y = restrict hz x b := by
  rw [projection,rel_graph hz,realize_restrictionAt,isRestriction_iff_eq hz]
  rfl

theorem projection_spec (h : Subset E b a) (κ x y : M) :
    Rel E (projection hz (vectors hz a κ) (vectors hz b κ) b) x y ↔
      E x (vectors hz a κ) ∧ y = restrict hz x b := by
  rw [rel_projection hz]
  exact ⟨fun hh => ⟨hh.1,hh.2.2⟩,fun ⟨hx,he⟩ => ⟨hx,he.symm ▸ (mem_vectors hz _ _ _).mpr
    (restrict_function hz ((mem_vectors hz _ _ _).mp hx) h),he⟩⟩

def isProjectionAt {n} (f K L b : Fin n) : Formula n :=
  .and (relationFormula.rename (ternaryVars f K L)) <|
    .all <| .all <| .iff (relAt f.succ.succ 1 0) <|
    .and (.member 1 K.succ.succ) <|
      .and (.member 0 L.succ.succ) (restrictionAt 0 1 b.succ.succ)

theorem isProjection_spec {n} (f K L b : Fin n) (p : Fin n → M) :
    Realize E (isProjectionAt f K L b) p ↔
      p f = projection hz (p K) (p L) (p b) := by
  simp only [isProjectionAt,realize_and,realize_rename,realize_relationFormula,Realize,realize_iff,
    realize_relAt,realize_restrictionAt,isRestriction_iff_eq hz]
  constructor
  · rintro ⟨hf,h⟩
    exact graph_ext hz hf (graph_relation hz _ _ _ _) fun x y =>
      (h x y).trans (rel_projection hz _ _ _ _ _).symm
  · intro he
    change IsRelation E (p f) (p K) (p L) ∧ _
    rw [he]
    refine ⟨graph_relation hz _ _ _ _,fun x y => ?_⟩
    change Rel E (p f) x y ↔ _
    rw [he]
    exact rel_projection hz _ _ _ _ _

private def fill : Formula 5 :=
  .or (relAt 2 0 1) (.and (.neg (.member 0 3)) (.equal 1 4))

private theorem fill_spec (i j y b t : M) :
    Realize E fill (extend i (extend j (extend y (params2 b t)))) ↔
      Rel E y i j ∨ (¬ E i b ∧ j = t) := by
  simp only [fill,realize_or,realize_relAt,realize_and,realize_neg,Realize]
  rfl

theorem extend_vector (hb : Subset E b a) (ht : E t κ) (hy : IsFunction E y b κ) :
    ∃ x, IsFunction E x a κ ∧ y = restrict hz x b := by
  let p := extend y (params2 b t)
  let x := graph hz fill p a κ
  have hx : IsFunction E x a κ := by
    apply graph_function hz
    · intro i j k _ _ _ hj hk
      rcases (fill_spec _ _ _ _ _).mp hj with hj|⟨hn,hj⟩ <;>
        rcases (fill_spec _ _ _ _ _).mp hk with hk|⟨hm,hk⟩
      · exact hy.1.2 _ _ _ hj hk
      · exact (hm (rel_typed hz hy.1.1 hj).1).elim
      · exact (hn (rel_typed hz hy.1.1 hk).1).elim
      exact hj.trans hk.symm
    intro i _
    by_cases hi : E i b
    · obtain ⟨j,hj⟩ := hy.2 _ hi
      exact ⟨j,(rel_typed hz hy.1.1 hj).2,(fill_spec _ _ _ _ _).mpr (.inl hj)⟩
    exact ⟨t,ht,(fill_spec _ _ _ _ _).mpr (.inr ⟨hi,rfl⟩)⟩
  refine ⟨x,hx,graph_ext hz hy.1.1 (restrict_relation hz hx.1.1) ?_⟩
  intro i j
  rw [rel_restrict hz]
  constructor
  · intro h
    obtain ⟨hi,hj⟩ := rel_typed hz hy.1.1 h
    exact ⟨(rel_graph hz _ _ _ _ _ _).mpr ⟨hb _ hi,hj,(fill_spec _ _ _ _ _).mpr (.inl h)⟩,hi⟩
  · rintro ⟨h,hi⟩
    have h' := ((rel_graph hz _ _ _ _ _ _).mp h).2.2
    exact ((fill_spec _ _ _ _ _).mp h').resolve_right fun hh => hh.1 hi

theorem projection_map (hu : Derived E hz κ C U) (hg : Good hz D κ U)
    (ha : Enumerated E (omega hz) a) (hr : IsWellOrder E r a)
    (hb : Enumerated E (omega hz) b) (hs : IsWellOrder E s b)
    (hW : Measure hz κ U a r W) (hZ : Measure hz κ U b s Z)
    (he : Extends E a r b s) :
    WForce.Map E (vectors hz a κ) W (vectors hz b κ) Z
      (projection hz (vectors hz a κ) (vectors hz b κ) b) := by
  have h := projection_spec hz he.1 κ
  refine ⟨⟨⟨graph_relation hz _ _ _ _,?_⟩,?_⟩,?_,?_⟩
  · intro x y z hxy hxz
    exact ((h _ _).mp hxy).2.trans ((h _ _).mp hxz).2.symm
  · exact fun x hx => ⟨_,(h _ _).mpr ⟨hx,rfl⟩⟩
  · intro y hy
    obtain ⟨t,ht⟩ := hu.free.proper.nonempty _ hu.free.proper.whole
    obtain ⟨x,hx,e⟩ := extend_vector hz he.1 ht ((mem_vectors hz _ _ _).mp hy)
    exact ⟨x,(h _ _).mpr ⟨(mem_vectors hz _ _ _).mpr hx,e⟩⟩
  intro X Y hY hX
  have hm := coherent hz hu hg ha ha r W b s Z _ hr hW hb hs hZ (identity_embed hz he)
  refine hm X Y (fun _ h' => ((hX _).mp h').1) hY ?_
  intro x y hx hy hxy
  have e := matches_diag hz he.1 ((mem_vectors hz _ _ _).mp hx) ((mem_vectors hz _ _ _).mp hy) hxy
  rw [hX x]
  constructor
  · rintro ⟨_,z,hz',hzY⟩
    have heq : z = y := ((h _ _).mp hz').2.trans e.symm
    exact heq ▸ hzY
  exact fun hy' => ⟨hx,y,(h _ _).mpr ⟨hx,e⟩,hy'⟩

end Berkeley.WMarginal
