import Boffa.BerkeleyWMarginalCore

/-! Finite recursion in the ground model. A trace records measures on successive
tails. The induction proof removes any chosen coordinate, without assuming the
internal natural numbers have standard length. -/
namespace Berkeley.WMarginal

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalFreeUltrafilter InternalFunctionUpdates
  InternalFunctionRestrictions InternalRelationOperations InternalHistoryInvariant
  InternalFiniteSets InternalWellOrders InternalInfiniteCardinals Tensor

universe u
variable {M : Type u} {E : M → M → Prop}

variable (hz : ZFModel E) {a b r s κ D K L U V W X Y i x y : M}

private def bounded : Formula 3 :=
  .all (.all (.implies (subsetAt 1 3) (.implies (injectionAt 0 1 2) (.member 1 4))))

private theorem bounded_spec (n a T : M) :
    Realize E bounded (extend n (params2 a T)) ↔
      ∀ b f, Subset E b a → IsInjection E f b n → E b T := by
  simp only [bounded,Realize,realize_subsetAt,realize_injectionAt]
  rfl

theorem induction_cut (ha : Enumerated E (omega hz) a) {k : ℕ}
    (φ : Formula (k + 1)) (p : Fin k → M) (P : M → Prop)
    (spec : ∀ b, Realize E φ (extend b p) ↔ P b)
    (step : ∀ b, (∀ i c, Cut E b i c → P c) → P b) : P a := by
  obtain ⟨T,hT⟩ := hz.separation k φ p (power hz a)
  have mem (b : M) : E b T ↔ Subset E b a ∧ P b := by rw [hT,mem_power hz,spec]
  obtain ⟨n,g,hn,hg,hgr⟩ := ha
  obtain ⟨f,hf⟩ := enumerated_injects hz (natural_isOrdinal hz hn) hg hgr
  suffices Realize E bounded (extend n (params2 a T)) from
    ((mem a).mp ((bounded_spec _ _ _).mp this _ _ (fun _ h => h) hf)).2
  refine omega_induction hz bounded (params2 a T) ((bounded_spec _ _ _).mpr ?_) ?_ n hn
  · intro b f hba h
    refine (mem b).mpr ⟨hba,step b ?_⟩
    intro i c hc
    obtain ⟨y,hy⟩ := h.1.2 i hc.1
    exact (mem_empty hz _ (rel_typed hz h.1.1.1 hy).2).elim
  · intro m _ ih
    apply (bounded_spec _ _ _).mpr
    intro b g hba h
    refine (mem b).mpr ⟨hba,step b ?_⟩
    intro i c hc
    rw [cut_eq hz hc] at h
    obtain ⟨f',hf'⟩ := injection_remove_point hz (B := m) (b := m) h hc.out
    exact ((mem c).mp ((bounded_spec m a T).mp ih c f' (fun _ h' => hba _ (hc.sub _ h')) hf')).2

def First (E : M → M → Prop) (a r i : M) : Prop :=
  ∀ j, E j a → ¬ Rel E r j i

def firstAt {n} (a r i : Fin n) : Formula n :=
  .all (.implies (.member 0 a.succ) (.neg (relAt r.succ 0 i.succ)))

theorem first_spec {n} (a r i : Fin n) (p : Fin n → M) :
    Realize E (firstAt a r i) p ↔ First E (p a) (p r) (p i) := by
  simp only [firstAt,First,Realize,realize_neg,realize_relAt]
  rfl

def Step (hz : ZFModel E) (κ U r F a W : M) : Prop :=
  (a = empty hz ∧ IsSingleton E W (vectors hz a κ)) ∨
  ∃ i b V, Cut E a i b ∧ First E a r i ∧ Rel E F b V ∧ Push hz (vectors hz a κ) i U V W

/-- Context [a,W,κ,U,r,F,∅], followed by K, then i,b,V. -/
def stepFormula : Formula 7 :=
  .exists_ (.and (vectorsAt 1 3 0) (.or
    (.and (.equal 1 7) (singletonFormula.rename (binaryVars 2 0)))
    (.exists_ (.exists_ (.exists_ (.and (cutAt 4 2 1) (.and (firstAt 4 8 2)
      (.and (relAt 9 1 0) (pushAt 3 2 7 0 5)))))))))

theorem step_spec (p : Fin 7 → M) (he : p 6 = empty hz) :
    Realize E stepFormula p ↔ Step hz (p 2) (p 3) (p 4) (p 5) (p 0) (p 1) := by
  simp only [stepFormula,realize_exists,realize_and,vectors_spec,realize_or,Realize,
    realize_rename,realize_singletonFormula,cut_spec,first_spec,realize_relAt,push_spec hz]
  constructor
  · rintro ⟨K,hK,k⟩
    have e : K = vectors hz (p 0) (p 2) := vectors_eq hz hK
    subst K
    rcases k with ⟨h,h'⟩|h
    · exact Or.inl ⟨h.trans he,h'⟩
    exact Or.inr h
  · intro h
    refine ⟨vectors hz (p 0) (p 2),fun x => mem_vectors hz _ _ _,?_⟩
    rcases h with ⟨h,h'⟩|h
    · exact Or.inl ⟨h.trans he.symm,h'⟩
    exact Or.inr h

def Trace (hz : ZFModel E) (κ U r F : M) : Prop :=
  ∀ a W, Rel E F a W → Step hz κ U r F a W

def Measure (hz : ZFModel E) (κ U a r W : M) : Prop :=
  ∃ F, Rel E F a W ∧ Trace hz κ U r F

def measureAt {n} (κ U a r W e : Fin n) : Formula n :=
  .exists_ (.and (relAt 0 a.succ W.succ)
    (.all (.all (.implies (relAt 2 1 0)
      (stepFormula.rename (Fin.cases 1 (Fin.cases 0
        (InternalHistoryInvariant.fiveVars κ.succ.succ.succ U.succ.succ.succ r.succ.succ.succ
          2 e.succ.succ.succ))))))))

theorem measure_spec {n} (κ U a r W e : Fin n) (p : Fin n → M) (he : p e = empty hz) :
    Realize E (measureAt κ U a r W e) p ↔ Measure hz (p κ) (p U) (p a) (p r) (p W) := by
  simp only [measureAt,Measure,Trace,realize_exists,realize_and,Realize,realize_relAt,realize_rename]
  apply exists_congr
  intro F
  apply and_congr_right
  intro _
  refine forall_congr' fun b => forall_congr' fun V => imp_congr_right fun _ => ?_
  exact step_spec hz _ he

theorem Trace.add {F : M} (h : Trace hz κ U r F) (hstep : Step hz κ U r F a W) :
    Measure hz κ U a r W := by
  refine ⟨update hz F a W,rel_update_at hz _ _ _,?_⟩
  intro b Y hrel
  have hs : Step hz κ U r F b Y := by
    rcases (rel_update hz _ _ _ _ _).mp hrel with h'|⟨rfl,rfl⟩
    · exact h _ _ h'
    exact hstep
  rcases hs with h'|⟨i,c,V,hc,hi,hv,hp⟩
  · exact Or.inl h'
  exact Or.inr ⟨i,c,V,hc,hi,(rel_update hz _ _ _ _ _).mpr (Or.inl hv),hp⟩

theorem measure_empty (κ U r : M) :
    Measure hz κ U (empty hz) r (singleton hz (vectors hz (empty hz) κ)) := by
  apply Trace.add hz (F := empty hz)
  · exact fun b Y h => (not_rel_empty hz _ _ h).elim
  exact Or.inl ⟨rfl,isSingleton_singleton hz _⟩

theorem Measure.start (h : Measure hz κ U (empty hz) r W) :
    W = singleton hz (vectors hz (empty hz) κ) := by
  obtain ⟨F,hrel,ht⟩ := h
  rcases ht _ _ hrel with h|⟨i,_,_,hc,_⟩
  · exact (isSingleton_iff hz _ _).mp h.2
  exact (mem_empty hz _ hc.1).elim

theorem Measure.peel (h : Measure hz κ U a r W) (hr : IsWellOrder E r a)
    (hc : Cut E a i b) (hi : First E a r i) :
    ∃ V, Measure hz κ U b r V ∧ Push hz (vectors hz a κ) i U V W := by
  obtain ⟨F,hrel,ht⟩ := h
  rcases ht _ _ hrel with he|⟨j,c,V,hc',hj,hv,hp⟩
  · exact (mem_empty hz i (he.1 ▸ hc.1)).elim
  have e : i = j :=
    ((hr.2.2.1 i j hc.1 hc'.1).resolve_left (hj i hc.1)).resolve_right (hi j hc'.1)
  subst j
  have ec : c = b := hz.extensionality _ _ fun k => (hc'.2 _).trans (hc.2 _).symm
  subst c
  exact ⟨V,⟨F,hv,ht⟩,hp⟩

theorem Measure.advance (h : Measure hz κ U b r V) (hc : Cut E a i b) (hi : First E a r i)
    (hp : Push hz (vectors hz a κ) i U V W) : Measure hz κ U a r W := by
  obtain ⟨F,hv,ht⟩ := h
  exact Trace.add hz ht (Or.inr ⟨i,b,V,hc,hi,hv,hp⟩)

end Berkeley.WMarginal
