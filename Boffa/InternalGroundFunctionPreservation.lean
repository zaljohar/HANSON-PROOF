import Boffa.InternalSimultaneousSelection
import Boffa.InternalSetNameZF
import Boffa.InternalCheckTransport
import Boffa.InitialEmbeddingNaturals

/-!
# Ground values for functions on old internally small domains

Uniform forcing formulas and the actual internal simultaneous-refinement
theorem select all old values at one condition of the supplied generic.
The range is an arbitrary actual ground set; no size bound is imposed on it.
-/

namespace Boffa.InternalGroundFunctionPreservation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalRankReservoir InternalRelationOperations InternalForcingCardinals
  InternalFullNameDecisions InternalNoNewSubsets InternalCheckNames
  ForcingSemantics ForcingTranslation GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

def tripleEnv {A : Type u} (x y z : A) : Fin 3 → A := extend x (params2 y z)

theorem map_tripleEnv {A B : Type u} (f : A → B) (x y z : A) :
    (fun i => f (tripleEnv x y z i)) = tripleEnv (f x) (f y) (f z) := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

/-- In `[τ,σ,x,y,p,P,r,t,b]`, select the forcing-translation valuation
`[p,P,r,σ,τ,b]`. -/
def checkedVariables : Fin 6 → Fin 9 :=
  Fin.cases 4 (Fin.cases 5 (Fin.cases 6 (Fin.cases 1 (Fin.cases 0 (fun _ => 8)))))

theorem checked_valuation (τ σ : M) (env : Fin 7 → M) :
    (fun i => extend τ (extend σ env) (checkedVariables i)) =
      valuation (InternalSetNameRepresentation.parameters (env 3) (env 4))
        (env 2) (tripleEnv σ τ (env 6)) := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

/-- Slots `[x,y,p,P,r,t,b]`. The first two arguments of a standard formula
are the actual check names of x and y; its third argument is the name b. -/
def checkedForcingFormula (a : Formula 3) : Formula 7 :=
  (((checkAt 2 1 7).and (checkAt 3 0 7)).and
    ((InternalSetNameRepresentation.language.translate a).rename checkedVariables)).exists_.exists_

noncomputable def valueParameters (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (b : Name hZF hAC I) : Fin 4 → M :=
  extend (InternalManuscriptDecisions.forcing hZF hAC I).carrier
    (extend (orderGraph hZF hAC I) (params2 (empty hZF) b.val))

theorem realize_checkedForcingFormula (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (p : Condition hZF hAC I) (a : Formula 3) (b : Name hZF hAC I) (x y : M) :
    Realize E (checkedForcingFormula a)
      (extend x (extend y (extend p.val (valueParameters hZF hAC I b)))) ↔
      Forces (atomic hZF hAC I) p a
        (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b) := by
  simp only [checkedForcingFormula, valueParameters, realize_exists, realize_and,
    realize_checkAt, realize_rename, checked_valuation]
  constructor
  · rintro ⟨σ, τ, ⟨hx, hy⟩, hφ⟩
    have hσ : σ = check hZF (empty hZF) x := (isCheck_iff_eq hZF _ _ _).mp hx
    have hτ : τ = check hZF (empty hZF) y := (isCheck_iff_eq hZF _ _ _).mp hy
    subst σ
    subst τ
    apply (realize_translate (representation hZF hAC I) p a
      (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b)).mp
    simpa only [map_tripleEnv] using! hφ
  · intro hφ
    refine ⟨check hZF (empty hZF) x, check hZF (empty hZF) y,
      ⟨isCheck_check hZF _ _, isCheck_check hZF _ _⟩, ?_⟩
    simpa only [map_tripleEnv] using!
      (realize_translate (representation hZF hAC I) p a
        (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b)).mpr hφ

def selectedVariables : Fin 7 → Fin 8 :=
  Fin.cases 1 (Fin.cases 0 (Fin.cases 2 (Fin.cases 4
    (Fin.cases 5 (Fin.cases 6 (fun _ => 7))))))

/-- Slots `[x,p,T,P,r,t,b]`: this condition selects one old target value. -/
def selectedFormula (a : Formula 3) : Formula 7 :=
  ((Formula.member 0 3).and
    ((checkedForcingFormula a).rename selectedVariables)).exists_

theorem selected_valuation (y x p T : M) (params : Fin 4 → M) :
    (fun i => extend y (extend x (extend p (extend T params))) (selectedVariables i)) =
      extend x (extend y (extend p params)) := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem realize_selectedFormula (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (p : Condition hZF hAC I) (a : Formula 3) (b : Name hZF hAC I) (x T : M) :
    Realize E (selectedFormula a)
      (extend x (extend p.val (extend T (valueParameters hZF hAC I b)))) ↔
      ∃ y : M, E y T ∧ Forces (atomic hZF hAC I) p a
        (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b) := by
  simp only [selectedFormula, realize_exists, realize_and, Realize,
    realize_rename, selected_valuation, realize_checkedForcingFormula]
  rfl

/-- One actual generic condition simultaneously forces a standard relation
between every old input and some old target value. -/
theorem simultaneous_old_values_of_witnesses (hZF : ZFModel E) (hAC : Choice E)
    {I X s e : M} (hw : Witnesses hZF X (kappa hZF hAC) (mu hZF hAC) s e) (T : M)
    (a : Formula 3) (b : Name hZF hAC I)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (htotal : ∀ x : M, E x X → ∃ y : M, E y T ∧
      Realize (relation (atomic hZF hAC I) G hG.filter) a
        (tripleEnv (embedding hZF hAC I G hG x) (embedding hZF hAC I G hG y)
          (nameClass (atomic hZF hAC I) G hG.filter b))) :
    ∃ p ∈ G, ∀ x : M, E x X → ∃ y : M, E y T ∧
      Forces (atomic hZF hAC I) p a
        (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b) := by
  have hmono : ∀ x : M, E x X → ∀ p q : Condition hZF hAC I,
      q ≤ p →
      Realize E (selectedFormula a)
        (extend x (extend p.val (extend T (valueParameters hZF hAC I b)))) →
      Realize E (selectedFormula a)
        (extend x (extend q.val (extend T (valueParameters hZF hAC I b)))) := by
    intro x _ p q hqp hsel
    obtain ⟨y, hy, ha⟩ := (realize_selectedFormula hZF hAC I p a b x T).mp hsel
    exact (realize_selectedFormula hZF hAC I q a b x T).mpr
      ⟨y, hy, forces_mono _ hqp a _ ha⟩
  have hwitness : ∀ x : M, E x X → ∃ p ∈ G,
      Realize E (selectedFormula a)
        (extend x (extend p.val (extend T (valueParameters hZF hAC I b)))) := by
    intro x hx
    obtain ⟨y, hy, ha⟩ := htotal x hx
    have ha' : Realize (relation (atomic hZF hAC I) G hG.filter) a
        (fun i => nameClass (atomic hZF hAC I) G hG.filter
          (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b i)) := by
      simpa only [map_tripleEnv] using! ha
    obtain ⟨p, hpG, hp⟩ := (truth hZF hAC I G hG a
      (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b)).mp ha'
    exact ⟨p, hpG, (realize_selectedFormula hZF hAC I p a b x T).mpr ⟨y, hy, hp⟩⟩
  obtain ⟨p, hpG, hp⟩ := InternalSimultaneousSelection.generic_simultaneous_of_witnesses
    hZF hAC hw (selectedFormula a) (extend T (valueParameters hZF hAC I b))
    hmono G hG hwitness
  exact ⟨p, hpG, fun x hx => (realize_selectedFormula hZF hAC I p a b x T).mp (hp x hx)⟩

theorem simultaneous_old_values (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF)) (T : M)
    (a : Formula 3) (b : Name hZF hAC I)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (htotal : ∀ x : M, E x X → ∃ y : M, E y T ∧
      Realize (relation (atomic hZF hAC I) G hG.filter) a
        (tripleEnv (embedding hZF hAC I G hG x) (embedding hZF hAC I G hG y)
          (nameClass (atomic hZF hAC I) G hG.filter b))) :
    ∃ p ∈ G, ∀ x : M, E x X → ∃ y : M, E y T ∧
      Forces (atomic hZF hAC I) p a
        (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b) := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses_for_subset hZF hAC hX
  exact simultaneous_old_values_of_witnesses hZF hAC hw T a b G hG htotal

theorem checked_forcing_sound (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (p : Condition hZF hAC I) (hpG : p ∈ G) (a : Formula 3)
    (b : Name hZF hAC I) (x y : M)
    (ha : Forces (atomic hZF hAC I) p a
      (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b)) :
    Realize (relation (atomic hZF hAC I) G hG.filter) a
      (tripleEnv (embedding hZF hAC I G hG x) (embedding hZF hAC I G hG y)
        (nameClass (atomic hZF hAC I) G hG.filter b)) := by
  have h := (truth hZF hAC I G hG a
    (tripleEnv (checkName hZF hAC I x) (checkName hZF hAC I y) b)).mpr ⟨p, hpG, ha⟩
  simpa only [map_tripleEnv] using! h

noncomputable def groundEmbedding (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) :
    InitialEmbedding E (relation (atomic hZF hAC I) G hG.filter) :=
  InternalCheckTransport.checkEmbedding hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) (topCondition hZF hAC I)
    (le_topCondition hZF hAC I) G hG

theorem groundEmbedding_apply (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) (x : M) :
    groundEmbedding hZF hAC I G hG x = embedding hZF hAC I G hG x := rfl

/-- Every function in the full quotient from an old subset of D into an
arbitrary old target is exactly the check image of an actual ground function.
The decoded graph is obtained by Separation in X × T from one forcing
condition; the target T has no cardinal or rank restriction. -/
theorem no_new_functions_of_witnesses (hZF : ZFModel E) (hAC : Choice E)
    {I X s e : M} (hw : Witnesses hZF X (kappa hZF hAC) (mu hZF hAC) s e) (T : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (f : Carrier (atomic hZF hAC I) G hG.filter)
    (hf : IsFunction (relation (atomic hZF hAC I) G hG.filter) f
      (embedding hZF hAC I G hG X) (embedding hZF hAC I G hG T)) :
    ∃ g : M, IsFunction E g X T ∧ f = embedding hZF hAC I G hG g := by
  let Q := relation (atomic hZF hAC I) G hG.filter
  have hQ : ZFModel Q := InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
  let j := groundEmbedding hZF hAC I G hG
  obtain ⟨b, rfl⟩ := nameClass_surjective (atomic hZF hAC I) G hG.filter f
  have htotal : ∀ x : M, E x X → ∃ y : M, E y T ∧
      Realize Q (relAt 2 0 1)
        (tripleEnv (j x) (j y) (nameClass (atomic hZF hAC I) G hG.filter b)) := by
    intro x hx
    obtain ⟨z, hxz⟩ := hf.2 (j x) ((j.mem_iff x X).mpr hx)
    obtain ⟨y, hy, rfl⟩ := j.members T z (rel_typed hQ hf.1.1 hxz).2
    exact ⟨y, hy, (realize_relAt Q 2 0 1 _).mpr hxz⟩
  obtain ⟨p, hpG, hp⟩ := simultaneous_old_values_of_witnesses hZF hAC hw T
    (relAt 2 0 1) b G hG htotal
  let φ := checkedForcingFormula (relAt 2 0 1)
  let η := extend p.val (valueParameters hZF hAC I b)
  let g := graph hZF φ η X T
  have hsound : ∀ x y : M, Realize E φ (extend x (extend y η)) →
      Rel Q (nameClass (atomic hZF hAC I) G hG.filter b) (j x) (j y) := by
    intro x y hxy
    have hforced := (realize_checkedForcingFormula hZF hAC I p (relAt 2 0 1) b x y).mp hxy
    exact (realize_relAt Q 2 0 1 _).mp
      (checked_forcing_sound hZF hAC I G hG p hpG (relAt 2 0 1) b x y hforced)
  have hg : IsFunction E g X T := by
    apply graph_function hZF φ η X T
    · intro x y z _ _ _ hxy hxz
      exact j.injective (hf.1.2 (j x) (j y) (j z) (hsound x y hxy) (hsound x z hxz))
    · intro x hx
      obtain ⟨y, hy, hforced⟩ := hp x hx
      exact ⟨y, hy, (realize_checkedForcingFormula hZF hAC I p (relAt 2 0 1) b x y).mpr hforced⟩
  have himage : IsFunction Q (j g) (j X) (j T) := j.map_function hZF hQ hg
  have hforward : ∀ x y : M, Rel E g x y →
      Rel Q (nameClass (atomic hZF hAC I) G hG.filter b) (j x) (j y) := by
    intro x y hxy
    exact hsound x y ((rel_graph hZF φ η X T x y).mp hxy).2.2
  refine ⟨g, hg, ?_⟩
  apply graph_ext hQ hf.1.1 himage.1.1
  intro u v
  constructor
  · intro huv
    have hb := rel_typed hQ hf.1.1 huv
    obtain ⟨x, hx, rfl⟩ := j.members X u hb.1
    obtain ⟨y, _, rfl⟩ := j.members T v hb.2
    obtain ⟨z, hxz⟩ := hg.2 x hx
    have heq : j y = j z := hf.1.2 (j x) (j y) (j z) huv (hforward x z hxz)
    rw [heq]
    exact (j.rel_iff hZF hQ g x z).mpr hxz
  · intro huv
    have hb := rel_typed hQ himage.1.1 huv
    obtain ⟨x, _, rfl⟩ := j.members X u hb.1
    obtain ⟨y, _, rfl⟩ := j.members T v hb.2
    exact hforward x y ((j.rel_iff hZF hQ g x y).mp huv)

theorem no_new_functions (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF)) (T : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (f : Carrier (atomic hZF hAC I) G hG.filter)
    (hf : IsFunction (relation (atomic hZF hAC I) G hG.filter) f
      (embedding hZF hAC I G hG X) (embedding hZF hAC I G hG T)) :
    ∃ g : M, IsFunction E g X T ∧ f = embedding hZF hAC I G hG g := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses_for_subset hZF hAC hX
  exact no_new_functions_of_witnesses hZF hAC hw T G hG f hf

/-- The full short-sequence preservation claim: the target can be any
ground set, and the domain any ground ordinal below the exact κ. -/
theorem no_new_short_functions (hZF : ZFModel E) (hAC : Choice E)
    {I α : M} (hα : E α (kappa hZF hAC)) (T : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (f : Carrier (atomic hZF hAC I) G hG.filter)
    (hf : IsFunction (relation (atomic hZF hAC I) G hG.filter) f
      (embedding hZF hAC I G hG α) (embedding hZF hAC I G hG T)) :
    ∃ g : M, IsFunction E g α T ∧ f = embedding hZF hAC I G hG g := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses hZF hAC
  obtain ⟨d, hd⟩ := witnesses_common_bound hZF hw α hα
  exact no_new_functions_of_witnesses hZF hAC
    ⟨hw.1, hw.2.1, hw.2.2.1, hd⟩ T G hG f hf

/-- Every internally finite sequence in the quotient with entries from
an old target is itself old. Its length need not be externally standard. -/
theorem no_new_finite_sequences (hZF : ZFModel E) (hAC : Choice E) (I T : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (f : Carrier (atomic hZF hAC I) G hG.filter)
    (hf : InternalFiniteSequences.IsFiniteSequence
      (relation (atomic hZF hAC I) G hG.filter) f (embedding hZF hAC I G hG T)) :
    ∃ g : M, InternalFiniteSequences.IsFiniteSequence E g T ∧
      f = embedding hZF hAC I G hG g := by
  let Q := relation (atomic hZF hAC I) G hG.filter
  have hQ : ZFModel Q := InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
  let j := groundEmbedding hZF hAC I G hG
  obtain ⟨n, hn, hfn⟩ := (InternalFiniteSequences.finiteSequence_iff hQ f (j T)).mp hf
  rw [← j.map_omega hZF hQ] at hn
  obtain ⟨m, hm, rfl⟩ := j.members (InternalOmega.omega hZF) n hn
  have hmD : Subset E m (reservoir hZF) := fun x hx =>
    omega_subset_reservoir hZF x (InternalOmega.omega_transitive hZF m hm x hx)
  obtain ⟨g, hg, hfg⟩ := no_new_functions hZF hAC hmD T G hG f hfn
  exact ⟨g, (InternalFiniteSequences.finiteSequence_iff hZF g T).mpr ⟨m, hm, hg⟩, hfg⟩

/-- The complete internally finite sequence set over every old target is
the image of the corresponding complete ground sequence set. -/
theorem preserved_finiteSequences (hZF : ZFModel E) (hAC : Choice E) (I T : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) :
    embedding hZF hAC I G hG (InternalFiniteSequences.finiteSequences hZF T) =
      InternalFiniteSequences.finiteSequences
        (InternalSetNameZF.manuscript_zfModel hZF hAC I G hG)
        (embedding hZF hAC I G hG T) := by
  let Q := relation (atomic hZF hAC I) G hG.filter
  have hQ : ZFModel Q := InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
  let j := groundEmbedding hZF hAC I G hG
  apply hQ.extensionality
  intro f
  change Q f (j (InternalFiniteSequences.finiteSequences hZF T)) ↔
    Q f (InternalFiniteSequences.finiteSequences hQ (j T))
  rw [InternalFiniteSequences.mem_finiteSequences hQ (j T) f]
  constructor
  · intro hf
    obtain ⟨g, hg, rfl⟩ := j.members (InternalFiniteSequences.finiteSequences hZF T) f hf
    exact (j.finiteSequence_iff hZF hQ g T).mpr
      ((InternalFiniteSequences.mem_finiteSequences hZF T g).mp hg)
  · intro hf
    obtain ⟨g, hg, rfl⟩ := no_new_finite_sequences hZF hAC I T G hG f hf
    exact (j.mem_iff g (InternalFiniteSequences.finiteSequences hZF T)).mpr
      ((InternalFiniteSequences.mem_finiteSequences hZF T g).mpr hg)

end Boffa.InternalGroundFunctionPreservation
