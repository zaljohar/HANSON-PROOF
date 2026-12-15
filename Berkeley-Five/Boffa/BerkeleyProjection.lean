import Mathlib.Order.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.Hom.Basic
import Mathlib.Data.List.Nodup
import Boffa.BerkeleyPrikry

/-!
# Finite coordinate forcing, Section 6

An ordered finite set of coordinates is a list without repetitions.
Restriction of the order is represented by the sublist relation. We use
the ambient natural numbers, finite lists and predicates throughout. The
typed names at the end use actual pairs as indices for checked pairs.
Application in a nonstandard ground model needs an internal representation
of the construction, including the internally finite orders and names.
-/

namespace Berkeley.Projection

variable {J : Type*}

/-- Interleave two finite orders agreeing on their common coordinates. -/
theorem merge_orders {a b c : List J}
    (ha : a.Nodup) (hb : b.Nodup)
    (ca : c.Sublist a) (cb : c.Sublist b)
    (cover : ∀ i, i ∈ a → i ∈ b → i ∈ c) :
    ∃ d : List J, d.Nodup ∧ a.Sublist d ∧ b.Sublist d ∧
      ∀ i, i ∈ d → i ∈ a ∨ i ∈ b := by
  induction a generalizing b c with
  | nil => exact ⟨b,hb,List.nil_sublist _,.refl _,fun _ h => .inr h⟩
  | cons x a ih =>
    obtain ⟨hx,ha'⟩ := List.nodup_cons.mp ha
    induction b with
    | nil => exact ⟨_,ha,.refl _,List.nil_sublist _,fun _ h => .inl h⟩
    | cons y b ihb =>
      obtain ⟨hy,hb'⟩ := List.nodup_cons.mp hb
      by_cases hxy : x ∈ y :: b
      · have xc := cover x (by simp) hxy
        obtain ⟨u,rfl,ua⟩ := (List.sublist_cons_iff.mp ca).resolve_left
          (fun h => hx (h.subset xc))
        rcases List.sublist_cons_iff.mp cb with ub | ⟨v,h,ub⟩
        · have ny : y ∉ x :: a := fun h => hy (ub.subset (cover y h (by simp)))
          obtain ⟨d,hd,ad,bd,sub⟩ := ihb hb' ub
            (fun i h k => cover i h (List.mem_cons_of_mem _ k))
          refine ⟨y :: d,List.nodup_cons.mpr ⟨fun h => (sub y h).elim ny hy,hd⟩,
            .cons _ ad,.cons_cons _ bd,?_⟩
          intro i hi
          rcases List.mem_cons.mp hi with rfl | h
          · exact .inr (by simp)
          · exact (sub i h).imp_right (List.mem_cons_of_mem _)
        · cases h
          have both : ∀ i, i ∈ a → i ∈ b → i ∈ u := by
            intro i hi hj
            exact (List.mem_cons.mp
              (cover i (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj))).resolve_left
                (fun e => hx (e ▸ hi))
          obtain ⟨d,hd,ad,bd,sub⟩ := ih ha' hb' ua ub both
          refine ⟨x :: d,List.nodup_cons.mpr ⟨fun h => (sub x h).elim hx hy,hd⟩,
            .cons_cons _ ad,.cons_cons _ bd,?_⟩
          intro i hi
          rcases List.mem_cons.mp hi with rfl | h
          · exact .inl (by simp)
          · exact (sub i h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · have ca' := (List.sublist_cons_iff.mp ca).resolve_right (by
          rintro ⟨u,rfl,_⟩
          exact hxy (cb.subset (by simp)))
        obtain ⟨d,hd,ad,bd,sub⟩ := ih ha' hb ca' cb
          (fun i h k => cover i (List.mem_cons_of_mem _ h) k)
        refine ⟨x :: d,List.nodup_cons.mpr ⟨fun h => (sub x h).elim hx hxy,hd⟩,
          .cons_cons _ ad,.cons _ bd,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | h
        · exact .inl (by simp)
        · exact (sub i h).imp_left (List.mem_cons_of_mem _)

open Prikry
variable {K : Type*} {U : (K → Prop) → Prop}

abbrev Vec (K : Type*) (a : List J) := {i // i ∈ a} → K

def restrict {a b : List J} (h : b.Sublist a) (f : Vec K a) : Vec K b :=
  fun i => f ⟨i, h.subset i.property⟩

theorem restrict_comp {a b c : List J} (ab : a.Sublist b) (bc : b.Sublist c) :
    (restrict ab : Vec K b → _) ∘ restrict bc = restrict (ab.trans bc) := rfl

section Ordered
variable [DecidableEq J]

def prepend {a : List J} (j : J) (x : K) (f : Vec K a) : Vec K (j :: a) :=
  fun i => if h : i.val = j then x else f ⟨i, (List.mem_cons.mp i.property).resolve_left h⟩

def unpack : (a : List J) → Block K a.length → Vec K a
  | [], _ => fun i => False.elim (List.not_mem_nil i.property)
  | j :: a, t => prepend j t.1 (unpack a t.2)

/-- Fubini measure on functions on the finite ordered set. -/
def product (U : (K → Prop) → Prop) (a : List J) (P : Vec K a → Prop) :=
  tensor U a.length (fun t => P (unpack a t))

theorem product_measure (hu : Measure U) (a : List J) : Measure (product U a) := by
  have h := measure_tensor hu a.length
  refine ⟨h.top, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨x,hx⟩ := h.witness hP
    exact ⟨unpack a x,hx⟩
  · intro P Q hP hPQ
    exact h.mono hP (fun x hx => hPQ _ hx)
  · intro P Q hP hQ
    exact h.inter hP hQ
  · intro P hP
    exact h.countable (fun n x => P n (unpack a x)) hP
  · intro P
    exact h.ultra (fun x => P (unpack a x))

theorem product_homogeneous {C : Type*} (hu : Measure U)
    (hc : Homogeneous U C) (a : List J) : Homogeneous (product U a) C :=
  fun f => homogeneous_tensor hu hc a.length (fun x => f (unpack a x))

theorem product_cons (j : J) (a : List J) (P : Vec K (j :: a) → Prop) :
    product U (j :: a) P ↔ U (fun x => product U a (fun f => P (prepend j x f))) := Iff.rfl

/-- A cylinder has the same measure as its base in the induced order. -/
theorem marginal (hu : Measure U) {a b : List J} (ha : a.Nodup) (h : b.Sublist a)
    (P : Vec K b → Prop) :
    product U a (fun f => P (restrict h f)) ↔ product U b P := by
  induction h with
  | slnil => exact Iff.rfl
  | @cons b a j h ih =>
    rw [product_cons]
    obtain ⟨hj,ha'⟩ := List.nodup_cons.mp ha
    have eq (x : K) (f : Vec K a) :
        restrict (.cons j h) (prepend j x f) = restrict h f := by
      funext i
      have ne : i.val ≠ j := fun e => hj (e ▸ h.subset i.property)
      simp only [restrict,prepend,dif_neg ne]
    simp only [eq,ih ha']
    constructor
    · intro hh
      exact (hu.witness hh).choose_spec
    · intro hh
      exact hu.mono hu.top (fun _ _ => hh)
  | @cons_cons b a j h ih =>
    rw [product_cons,product_cons]
    have eq (x : K) (f : Vec K a) :
        restrict (.cons_cons j h) (prepend j x f) = prepend j x (restrict h f) := by
      funext i
      by_cases e : i.val = j
      · simp only [restrict,prepend,dif_pos e]
      · simp only [restrict,prepend,dif_neg e]
    apply iff_of_eq
    apply congrArg U
    funext x
    simp only [eq]
    exact propext (ih (List.nodup_cons.mp ha).2 (fun f => P (prepend j x f)))
end Ordered

section Trees
variable {L : Type*} {V : (L → Prop) → Prop} {f : K → L}

def Preserves (U : (K → Prop) → Prop) (V : (L → Prop) → Prop) (f : K → L) :=
  ∀ P, U (fun x => P (f x)) ↔ V P

/-- Predicates off the image tree are set to True to keep successor sets large. -/
def imageTree (hu : Measure U) (hf : Preserves U V f) (T : Tree U) : Tree V where
  succ v y := (∃ t, Reach T t ∧ t.map f = v) →
    ∃ t x, Reach T t ∧ t.map f = v ∧ T.succ t x ∧ f x = y
  large := by
    intro v
    apply (hf _).mp
    by_cases e : ∃ t, Reach T t ∧ t.map f = v
    · obtain ⟨t,h,rfl⟩ := e
      exact hu.mono (T.large t) (fun x hx _ => ⟨t,x,h,rfl,hx,rfl⟩)
    · exact hu.mono hu.top (fun _ _ he => False.elim (e he))

theorem reach_image (hu : Measure U) (hf : Preserves U V f)
    {T : Tree U} {v : List L} :
    Reach (imageTree hu hf T) v ↔ ∃ t, Reach T t ∧ t.map f = v := by
  constructor
  · intro h
    induction h with
    | root => exact ⟨[],.root,rfl⟩
    | grow hv hy ih =>
      obtain ⟨t,x,ht,rfl,hx,rfl⟩ := hy ih
      exact ⟨_,.grow ht hx,List.map_append⟩
  · rintro ⟨t,ht,rfl⟩
    induction ht with
    | root => exact .root
    | @grow t x ht hx ih =>
      rw [List.map_append]
      exact .grow ih (fun _ => ⟨t,x,ht,rfl,hx,rfl⟩)

def project (hu : Measure U) (hf : Preserves U V f) (p : Condition U) : Condition V :=
  ⟨p.stem.map f,imageTree hu hf p.tree⟩

theorem project_mono (hu : Measure U) (hf : Preserves U V f)
    {p q : Condition U} (h : Extends q p) :
    Extends (project hu hf q) (project hu hf p) := by
  obtain ⟨v,hv,hv',h⟩ := h
  refine ⟨v.map f, by simp only [project,hv,List.map_append],
    (reach_image hu hf).mpr ⟨_,hv',rfl⟩,?_⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩ := (reach_image hu hf).mp hz
  exact (reach_image hu hf).mpr ⟨_,h t ht,List.map_append⟩

def pull (hf : Preserves U V f) (T : Tree V) : Tree U :=
  ⟨fun v x => T.succ (v.map f) (f x),fun _ => (hf _).mpr (T.large _)⟩

theorem reach_pull (hf : Preserves U V f) {T : Tree V} {v : List K}
    (h : Reach (pull hf T) v) : Reach T (v.map f) := by
  induction h with
  | root => exact .root
  | grow _ hx ih => rw [List.map_append]; exact .grow ih hx

def meet (hu : Measure U) (T S : Tree U) : Tree U :=
  ⟨fun v x => T.succ v x ∧ S.succ v x,fun v => hu.inter (T.large v) (S.large v)⟩

theorem reach_meet {hu : Measure U} {T S : Tree U} {v : List K}
    (h : Reach (meet hu T S) v) : Reach T v ∧ Reach S v := by
  induction h with
  | root => exact ⟨.root,.root⟩
  | grow _ hx ih => exact ⟨.grow ih.1 hx.1,.grow ih.2 hx.2⟩

def afterNode (T : Tree U) (v : List K) : Tree U :=
  ⟨fun t => T.succ (v ++ t),fun _ => T.large _⟩

theorem reach_afterNode {T : Tree U} {v t : List K}
    (hv : Reach T v) (ht : Reach (afterNode T v) t) : Reach T (v ++ t) := by
  induction ht with
  | root => simpa
  | grow _ hx ih => rw [← List.append_assoc]; exact .grow ih hx

/-- Lift an extension of the projection, preserving its new stem exactly. -/
theorem lift_projection (hu : Measure U) (hf : Preserves U V f)
    {p : Condition U} {q : Condition V} (h : Extends q (project hu hf p)) :
    ∃ r, Extends r p ∧ Extends (project hu hf r) q ∧ r.stem.map f = q.stem := by
  obtain ⟨v,hv,hv',_⟩ := h
  obtain ⟨t,ht,rfl⟩ := (reach_image hu hf).mp hv'
  let r : Condition U :=
    ⟨p.stem ++ t, meet hu (afterNode p.tree t) (pull hf q.tree)⟩
  have e : r.stem.map f = q.stem := by rw [hv]; exact List.map_append
  refine ⟨r,⟨t,rfl,ht,fun _ hz => reach_afterNode ht (reach_meet (hu := hu) hz).1⟩,
    ⟨[],by rw [List.append_nil]; exact e,.root,?_⟩,e⟩
  intro z hz
  obtain ⟨s,hs,rfl⟩ := (reach_image hu hf).mp hz
  exact reach_pull hf (reach_meet (hu := hu) hs).2

theorem attain_length (hu : Measure U) (p : Condition U) {n : Nat} (hn : p.stem.length ≤ n) :
    ∃ q, Extends q p ∧ q.stem.length = n := by
  obtain ⟨q,hq,e⟩ := lengthen hu p (n - p.stem.length)
  exact ⟨q,hq,e.trans (Nat.add_sub_of_le hn)⟩

end Trees

section Amalgamation
variable [DecidableEq J]
variable {a b c d : List J}

/-- Unite vectors with matching coordinates. -/
def glue (_ad : a.Sublist d) (_bd : b.Sublist d)
    (sub : ∀ i, i ∈ d → i ∈ a ∨ i ∈ b)
    (f : Vec K a) (g : Vec K b) : Vec K d :=
  fun i => if h : i.val ∈ a then f ⟨i,h⟩ else g ⟨i,(sub i i.property).resolve_left h⟩

theorem glue_left (ad : a.Sublist d) (bd : b.Sublist d)
    (sub : ∀ i, i ∈ d → i ∈ a ∨ i ∈ b)
    (f : Vec K a) (g : Vec K b) :
    restrict ad (glue ad bd sub f g) = f := by
  funext i
  simp only [restrict,glue,dif_pos i.property]

theorem glue_right (ca : c.Sublist a) (cb : c.Sublist b)
    (cover : ∀ i, i ∈ a → i ∈ b → i ∈ c)
    (ad : a.Sublist d) (bd : b.Sublist d)
    (sub : ∀ i, i ∈ d → i ∈ a ∨ i ∈ b)
    {f : Vec K a} {g : Vec K b} (h : restrict ca f = restrict cb g) :
    restrict bd (glue ad bd sub f g) = g := by
  funext i
  by_cases hi : i.val ∈ a
  · simp only [restrict,glue,dif_pos hi]
    exact congrFun h ⟨i,cover i hi i.property⟩
  · simp only [restrict,glue,dif_neg hi]

theorem glue_stems (ca : c.Sublist a) (cb : c.Sublist b)
    (cover : ∀ i, i ∈ a → i ∈ b → i ∈ c)
    (ad : a.Sublist d) (bd : b.Sublist d)
    (sub : ∀ i, i ∈ d → i ∈ a ∨ i ∈ b)
    {s : List (Vec K a)} {t : List (Vec K b)}
    (h : s.map (restrict ca) = t.map (restrict cb)) :
    ∃ w : List (Vec K d), w.map (restrict ad) = s ∧ w.map (restrict bd) = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => cases h
  | cons f s ih =>
    cases t with
    | nil => cases h
    | cons g t =>
      obtain ⟨he,hst⟩ := List.cons.inj h
      obtain ⟨w,ha,hb⟩ := ih hst
      refine ⟨glue ad bd sub f g :: w,?_,?_⟩
      · rw [List.map_cons,glue_left,ha]
      · rw [List.map_cons,glue_right ca cb cover ad bd sub he,hb]

abbrev Local (U : (K → Prop) → Prop) (a : List J) := Condition (product U a)

def projectTo (hu : Measure U) (ha : a.Nodup) (ca : c.Sublist a) (p : Local U a) :
    Local U c := project (product_measure hu a) (marginal hu ha ca) p

theorem lift_to (hu : Measure U) (ha : a.Nodup) (ca : c.Sublist a)
    {p : Local U a} {q : Local U c} (h : Extends q (projectTo hu ha ca p)) :
    ∃ r, Extends r p ∧ Extends (projectTo hu ha ca r) q ∧ r.stem.map (restrict ca) = q.stem :=
  lift_projection (product_measure hu a) (marginal hu ha ca) h

/-- Intersect pullbacks after the two stems have been joined. -/
theorem meet_at_stem (hu : Measure U) (hd : d.Nodup) (ad : a.Sublist d) (bd : b.Sublist d)
    {p : Local U a} {q : Local U b} {w : List (Vec K d)}
    (hp : w.map (restrict ad) = p.stem) (hq : w.map (restrict bd) = q.stem) :
    ∃ r : Local U d, Extends (projectTo hu hd ad r) p ∧ Extends (projectTo hu hd bd r) q := by
  have hd' := product_measure hu d
  have fa : Preserves (product U d) (product U a) (restrict ad) := marginal hu hd ad
  have fb : Preserves (product U d) (product U b) (restrict bd) := marginal hu hd bd
  let r : Local U d := ⟨w,meet hd' (pull fa p.tree) (pull fb q.tree)⟩
  refine ⟨r, ⟨[],hp.trans (List.append_nil _).symm,.root,?_⟩,
    ⟨[],hq.trans (List.append_nil _).symm,.root,?_⟩⟩
  · intro z hz
    obtain ⟨s,hs,rfl⟩ := (reach_image hd' fa).mp hz
    exact reach_pull fa (reach_meet (hu := hd') hs).1
  · intro z hz
    obtain ⟨s,hs,rfl⟩ := (reach_image hd' fb).mp hz
    exact reach_pull fb (reach_meet (hu := hd') hs).2

/-- Lemma 7. Compatibility on exactly the shared coordinates suffices for
compatibility in the union. The common extension also specifies the merged order. -/
theorem amalgamate (hu : Measure U) (ha : a.Nodup) (hb : b.Nodup)
    (ca : c.Sublist a) (cb : c.Sublist b)
    (cover : ∀ i, i ∈ a → i ∈ b → i ∈ c) {p : Local U a} {q : Local U b}
    (h : ∃ z, Extends z (projectTo hu ha ca p) ∧ Extends z (projectTo hu hb cb q)) :
    ∃ (d : List J) (hd : d.Nodup) (ad : a.Sublist d) (bd : b.Sublist d) (r : Local U d),
      (∀ i, i ∈ d → i ∈ a ∨ i ∈ b) ∧
      Extends (projectTo hu hd ad r) p ∧ Extends (projectTo hu hd bd r) q := by
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨p',hp,_,ep⟩ := lift_to hu ha ca hz
  obtain ⟨q',hq,_,eq⟩ := lift_to hu hb cb hz'
  obtain ⟨d,hd,ad,bd,sub⟩ := merge_orders ha hb ca cb cover
  obtain ⟨w,hw,hw'⟩ := glue_stems ca cb cover ad bd sub (ep.trans eq.symm)
  obtain ⟨r,hr,hr'⟩ := meet_at_stem hu hd ad bd (p := p') (q := q') hw hw'
  exact ⟨d,hd,ad,bd,r,sub,hr.trans hp,hr'.trans hq⟩

theorem empty_compatible (hu : Measure U) (p q : Local U ([] : List J)) :
    ∃ z, Extends z p ∧ Extends z q := by
  have h := product_measure hu ([] : List J)
  obtain ⟨p',hp,ep⟩ := attain_length h p (Nat.le_max_left _ q.stem.length)
  obtain ⟨q',hq,eq⟩ := attain_length h q (Nat.le_max_right p.stem.length _)
  have uniq (s t : List (Vec K ([] : List J))) (e : s.length = t.length) : s = t := by
    induction s generalizing t with
    | nil => exact (List.length_eq_zero_iff.mp e.symm).symm
    | cons _ _ ih =>
      cases t with
      | nil => cases e
      | cons _ _ =>
        congr 1
        · funext i
          exact False.elim (List.not_mem_nil i.property)
        · exact ih _ (Nat.succ.inj e)
  obtain ⟨z,hz,hz'⟩ := Prikry.compatible h (p := p') (q := q') (uniq _ _ (ep.trans eq.symm))
  exact ⟨z,hz.trans hp,hz'.trans hq⟩

/-- Disjoint coordinate sets admit a common extension unconditionally. -/
theorem amalgamate_disjoint (hu : Measure U) (ha : a.Nodup) (hb : b.Nodup)
    (dis : ∀ i, i ∈ a → i ∉ b) (p : Local U a) (q : Local U b) :
    ∃ (d : List J) (hd : d.Nodup) (ad : a.Sublist d) (bd : b.Sublist d) (r : Local U d),
      (∀ i, i ∈ d → i ∈ a ∨ i ∈ b) ∧
      Extends (projectTo hu hd ad r) p ∧ Extends (projectTo hu hd bd r) q :=
  amalgamate hu ha hb (List.nil_sublist a) (List.nil_sublist b)
    (fun i x y => False.elim (dis i x y)) (empty_compatible hu _ _)

end Amalgamation

section Composition
variable [DecidableEq J]
variable {a b c d : List J}

theorem same_paths {p q : Condition U} (e : p.stem = q.stem)
    (h : ∀ v, Reach p.tree v ↔ Reach q.tree v) : Extends p q ∧ Extends q p :=
  ⟨⟨[],e.trans (List.append_nil _).symm,.root,fun v => (h v).mp⟩,
    ⟨[],e.symm.trans (List.append_nil _).symm,.root,fun v => (h v).mpr⟩⟩

theorem project_reach (hu : Measure U) (ha : a.Nodup) (ba : b.Sublist a) (p : Local U a)
    (v : List (Vec K b)) :
    Reach (projectTo hu ha ba p).tree v ↔ ∃ s, Reach p.tree s ∧ s.map (restrict ba) = v :=
  reach_image (product_measure hu a) (marginal hu ha ba)

theorem project_self (hu : Measure U) (ha : a.Nodup) (p : Local U a) :
    Extends (projectTo hu ha (.refl a) p) p ∧ Extends p (projectTo hu ha (.refl a) p) := by
  apply same_paths
  · exact List.map_id p.stem
  · intro v
    rw [project_reach]
    change (∃ s, Reach p.tree s ∧ s.map id = v) ↔ _
    simp

/-- The two projections have the same stem and reachable nodes. -/
theorem project_comp (hu : Measure U) (ha : a.Nodup) (ba : b.Sublist a)
    (cb : c.Sublist b) (p : Local U a) :
    Extends (projectTo hu ha (cb.trans ba) p)
      (projectTo hu (ba.nodup ha) cb (projectTo hu ha ba p)) ∧
    Extends (projectTo hu (ba.nodup ha) cb (projectTo hu ha ba p))
      (projectTo hu ha (cb.trans ba) p) := by
  apply same_paths
  · change _ = (p.stem.map (restrict ba)).map (restrict cb)
    rw [List.map_map,restrict_comp]
    rfl
  · intro v
    rw [project_reach, project_reach]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,(project_reach hu ha ba p _).mpr ⟨t,ht,rfl⟩, List.map_map⟩
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (project_reach hu ha ba p _).mp hs
      exact ⟨_,ht,by rw [List.map_map,restrict_comp]⟩

/-- Enlarge a coordinate domain, filling new slots arbitrarily and pulling
back the old tree. -/
theorem enlarge (hu : Measure U) (ha : a.Nodup) (ba : b.Sublist a) (p : Local U b) :
    ∃ q : Local U a, Extends (projectTo hu ha ba q) p := by
  obtain ⟨x,_⟩ := hu.witness hu.top
  let extend (f : Vec K b) : Vec K a := fun i => if h : i.val ∈ b then f ⟨i,h⟩ else x
  have e : (restrict ba) ∘ extend = id := by
    funext f i
    simp only [Function.comp_apply,restrict,extend,dif_pos i.property,id_eq]
  let q : Local U a := ⟨p.stem.map extend,pull (marginal hu ha ba) p.tree⟩
  have eq : (projectTo hu ha ba q).stem = p.stem := by
    change (p.stem.map extend).map (restrict ba) = _
    rw [List.map_map,e,List.map_id]
  refine ⟨q,[],eq.trans (List.append_nil _).symm,.root,?_⟩
  intro v hv
  obtain ⟨t,ht,rfl⟩ := (project_reach hu ha ba q _).mp hv
  exact reach_pull (marginal hu ha ba) ht

end Composition

/-- Conditions with variable finite domains. The empty domain is permitted
as a degenerate forcing and provides a top element with empty stem. -/
structure Global (hu : Measure U) (J : Type*) [DecidableEq J] where
  order : List J
  nodup : order.Nodup
  cond : Local U order

namespace Global
variable [DecidableEq J]

instance {hu : Measure U} : Preorder (Global hu J) where
  le p q := ∃ h : q.order.Sublist p.order, Extends (projectTo hu p.nodup h p.cond) q.cond
  le_refl p := ⟨.refl _, (project_self hu p.nodup p.cond).1⟩
  le_trans p q r hpq hqr := by
    obtain ⟨ba,hba⟩ := hpq
    obtain ⟨cb,hcb⟩ := hqr
    exact ⟨cb.trans ba, (project_comp hu p.nodup ba cb p.cond).1.trans
      ((project_mono (product_measure hu q.order) (marginal hu q.nodup cb) hba).trans hcb)⟩

theorem mono (hu : Measure U) {p q : Global hu J} {c : List J} (cb : c.Sublist q.order)
    (h : p ≤ q) : Extends (projectTo hu p.nodup (cb.trans h.choose) p.cond)
      (projectTo hu q.nodup cb q.cond) := by
  obtain ⟨ba,hba⟩ := h
  exact (project_comp hu p.nodup ba cb p.cond).1.trans
    (project_mono (product_measure hu q.order) (marginal hu q.nodup cb) hba)

theorem dense (hu : Measure U) (b : List J) (p : Global hu J) :
    ∃ q, q ≤ p ∧ b ⊆ q.order := by
  induction b with
  | nil => exact ⟨p,le_refl _,List.nil_subset _⟩
  | cons j b ih =>
    obtain ⟨q,hqp,hb⟩ := ih
    by_cases h : j ∈ q.order
    · exact ⟨q,hqp,List.cons_subset.mpr ⟨h,hb⟩⟩
    · have hd := List.nodup_cons.mpr ⟨h,q.nodup⟩
      have e := List.Sublist.cons j (.refl q.order)
      obtain ⟨r,hr⟩ := enlarge hu hd e q.cond
      let s : Global hu J := ⟨j :: q.order,hd,r⟩
      have hsq : s ≤ q := ⟨e,hr⟩
      exact ⟨s,hsq.trans hqp,List.cons_subset_cons _ hb⟩

end Global
end Berkeley.Projection
namespace Berkeley.Projection
open Prikry
variable {J K : Type*} [DecidableEq J] {U : (K → Prop) → Prop}

namespace Global

def top (hu : Measure U) : Global hu J :=
  ⟨[],List.nodup_nil,⟨[],⟨fun _ _ => True,fun _ => (product_measure hu []).top⟩⟩⟩

theorem le_top (hu : Measure U) (p : Global hu J) : p ≤ top hu := by
  have all (v : List (Vec K ([] : List J))) : Reach (top hu).cond.tree v := by
    have aux (s : List (Vec K ([] : List J))) : Reach (top hu).cond.tree s.reverse := by
      induction s with
      | nil => exact .root
      | cons x v ih => rw [List.reverse_cons]; exact .grow ih True.intro
    simpa using aux v.reverse
  exact ⟨List.nil_sublist _,_,rfl,all _,fun _ _ => all _⟩

omit [DecidableEq J] in
theorem ordered_pair {i j : J} {a : List J} (hi : i ∈ a) (hj : j ∈ a) (hne : i ≠ j) :
    [i,j].Sublist a ∨ [j,i].Sublist a := by
  induction a with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons x a ih =>
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact .inl (.cons_cons _ (List.singleton_sublist.mpr
        ((List.mem_cons.mp hj).resolve_left (Ne.symm hne))))
    rcases List.mem_cons.mp hj with rfl | hj
    · exact .inr (.cons_cons _ (List.singleton_sublist.mpr hi'))
    exact (ih hi' hj).imp (.cons _) (.cons _)

/-- In a tensor measure two distinct coordinate slots disagree almost everywhere. -/
theorem off_diagonal (hu : Measure U) (hn : ∀ x, U (fun y => y ≠ x))
    {a : List J} (ha : a.Nodup) {i j : J} (hi : i ∈ a) (hj : j ∈ a) (hne : i ≠ j) :
    product U a (fun f => f ⟨i,hi⟩ ≠ f ⟨j,hj⟩) := by
  have sep {i j : J} (hne : i ≠ j) (h : [i,j].Sublist a) :
      product U a (fun f => f ⟨i,h.subset (by simp)⟩ ≠ f ⟨j,h.subset (by simp)⟩) := by
    apply (marginal hu ha h (fun f => f ⟨i,by simp⟩ ≠ f ⟨j,by simp⟩)).mpr
    rw [product_cons]
    refine hu.mono hu.top (fun x _ => ?_)
    rw [product_cons]
    refine hu.mono (hn x) (fun y hy => ?_)
    change prepend i x (prepend j y _) ⟨i,_⟩ ≠ prepend i x (prepend j y _) ⟨j,_⟩
    simpa [prepend,Ne.symm hne] using Ne.symm hy
  rcases ordered_pair hi hj hne with h | h
  · exact sep hne h
  · exact (product_measure hu a).mono (sep (Ne.symm hne) h) (fun _ e => Ne.symm e)

variable {hu : Measure U}

/-- An entry of the row at coordinate i is determined by a stem. -/
def Entry (p : Global hu J) (i : J) (n : Nat) (x : K) : Prop :=
  ∃ (hi : i ∈ p.order) (f : Vec K p.order), p.cond.stem[n]? = some f ∧ f ⟨i,hi⟩ = x

theorem Entry.unique {p : Global hu J} {i : J} {n : Nat} {x y : K}
    (hx : Entry p i n x) (hy : Entry p i n y) : x = y := by
  obtain ⟨_,f,hf,rfl⟩ := hx
  obtain ⟨_,g,hg,rfl⟩ := hy
  cases Option.some.inj (hf.symm.trans hg)
  rfl

theorem Entry.mono {p q : Global hu J} {i : J} {n : Nat} {x : K}
    (h : q ≤ p) (hx : Entry p i n x) : Entry q i n x := by
  obtain ⟨hi,f,hf,rfl⟩ := hx
  obtain ⟨h,v,hv,_,_⟩ := h
  have hn := (List.getElem?_eq_some_iff.mp hf).choose
  change q.cond.stem.map (restrict h) = p.cond.stem ++ v at hv
  have e := congrArg (fun s => s[n]?) hv
  simp only [List.getElem?_map,List.getElem?_append_left hn,hf] at e
  cases eg : q.cond.stem[n]? with
  | none => rw [eg] at e; cases e
  | some g =>
    rw [eg] at e
    cases Option.some.inj e
    exact ⟨h.subset hi,g,eg,rfl⟩

theorem dense_entry (hu : Measure U) (i : J) (n : Nat) (p : Global hu J) :
    ∃ q, q ≤ p ∧ ∃ x, Entry q i n x := by
  obtain ⟨q,hq,hb⟩ := dense hu [i] p
  have hi : i ∈ q.order := hb (by simp)
  obtain ⟨r,hr,e⟩ := lengthen (product_measure hu q.order) q.cond (n+1)
  let t : Global hu J := ⟨q.order,q.nodup,r⟩
  have ht : t ≤ q := ⟨.refl _, (project_self hu q.nodup r).1.trans hr⟩
  have hn : n < r.stem.length := by omega
  exact ⟨t,ht.trans hq,_,hi,_,List.getElem?_eq_getElem hn,rfl⟩

theorem dense_different (hu : Measure U) (hn : ∀ x, U (fun y => y ≠ x))
    {i j : J} (hne : i ≠ j) (p : Global hu J) :
    ∃ q, q ≤ p ∧ ∃ n x y, Entry q i n x ∧ Entry q j n y ∧ x ≠ y := by
  obtain ⟨q,hq,hb⟩ := dense hu [i,j] p
  have hi : i ∈ q.order := hb (by simp)
  have hj : j ∈ q.order := hb (by simp)
  have h := product_measure hu q.order
  obtain ⟨f,hf,hne'⟩ := h.witness
    (h.inter (q.cond.tree.large []) (off_diagonal hu hn q.nodup hi hj hne))
  obtain ⟨r,hr,e⟩ := enter q.cond (.grow .root hf)
  let t : Global hu J := ⟨q.order,q.nodup,r⟩
  have ht : t ≤ q := ⟨.refl _,(project_self hu q.nodup r).1.trans hr⟩
  have he : r.stem[q.cond.stem.length]? = some f := by rw [e]; exact List.getElem?_concat_length
  exact ⟨t,ht.trans hq,_,_,_,⟨hi,f,he,rfl⟩,⟨hj,f,he,rfl⟩,hne'⟩

/-- The union of stems along a directed family meeting the displayed dense
requirements produces pairwise distinct sequences. -/
theorem generic_rows {H : Set (Global hu J)}
    (directed : ∀ p ∈ H, ∀ q ∈ H, ∃ r ∈ H, r ≤ p ∧ r ≤ q)
    (entries : ∀ i n, ∃ p ∈ H, ∃ x, Entry p i n x)
    (diff : ∀ i j, i ≠ j → ∃ p ∈ H, ∃ n x y, Entry p i n x ∧ Entry p j n y ∧ x ≠ y) :
    ∃ r : J → Nat → K, Function.Injective r ∧
      ∀ i n x, r i n = x ↔ ∃ p ∈ H, Entry p i n x := by
  have h (i : J) (n : Nat) : ∃ x, ∃ p ∈ H, Entry p i n x := by
    obtain ⟨p,hp,x,hx⟩ := entries i n
    exact ⟨x,p,hp,hx⟩
  let r i n := (h i n).choose
  have spec (i : J) (n : Nat) (x : K) : r i n = x ↔ ∃ p ∈ H, Entry p i n x := by
    constructor
    · rintro rfl
      exact (h i n).choose_spec
    · rintro ⟨p,hp,hx⟩
      obtain ⟨q,hq,hy⟩ := (h i n).choose_spec
      obtain ⟨s,_,hsp,hsq⟩ := directed p hp q hq
      exact (hy.mono hsq).unique (hx.mono hsp)
  refine ⟨r,?_,spec⟩
  intro i j he
  by_contra hne
  obtain ⟨p,hp,n,x,y,hx,hy,hd⟩ := diff i j hne
  exact hd (((spec i n x).mpr ⟨p,hp,hx⟩).symm.trans
    ((congrFun he n).trans ((spec j n y).mpr ⟨p,hp,hy⟩)))

end Global
end Berkeley.Projection

namespace Berkeley.Projection
open Prikry
variable {J K : Type*} [DecidableEq J] {U : (K → Prop) → Prop}

namespace Global

section Renaming
variable {a b c : List J}

def relabel (σ : Equiv.Perm J) (e : b = a.map σ) : Vec K a ≃ Vec K b where
  toFun v i := v ⟨σ.symm i, by
    have h : i.val ∈ a.map σ := (congrArg (fun l => i.val ∈ l) e).mp i.property
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    rw [← eq,σ.symm_apply_apply]
    exact hj⟩
  invFun v i := v ⟨σ i, by rw [e]; exact List.mem_map_of_mem i.property⟩
  left_inv v := by
    funext i
    apply congrArg v
    exact Subtype.ext (σ.symm_apply_apply _)
  right_inv v := by
    funext i
    apply congrArg v
    exact Subtype.ext (σ.apply_symm_apply _)

theorem relabel_preserves (σ : Equiv.Perm J) (e : b = a.map σ) :
    Preserves (product U b) (product U a) (relabel σ e).symm := by
  subst b
  intro P
  induction a with
  | nil => exact Iff.rfl
  | cons i a ih =>
    change product U (σ i :: a.map σ) (fun x => P ((relabel σ (a := i :: a) rfl).symm x)) ↔ _
    rw [product_cons (σ i) (a.map σ),product_cons i a]
    apply iff_of_eq
    apply congrArg U
    funext x
    have eq (f : Vec K (a.map σ)) :
        (relabel σ (a := i :: a) rfl).symm (prepend (σ i) x f) =
          prepend i x ((relabel σ (a := a) rfl).symm f) := by
      funext j
      by_cases h : j.val = i
      · simp only [relabel,Equiv.coe_fn_symm_mk,prepend,dif_pos h,dif_pos (congrArg σ h)]
      · have h' : σ j ≠ σ i := fun he => h (σ.injective he)
        simp only [relabel,Equiv.coe_fn_symm_mk,prepend,dif_neg h,dif_neg h']
    simp only [eq]
    exact propext (ih (fun g => P (prepend i x g)))

def moveLocal (σ : Equiv.Perm J) (e : b = a.map σ) (p : Local U a) : Local U b :=
  ⟨p.stem.map (relabel σ e), pull (relabel_preserves σ e) p.tree⟩

theorem move_reach (σ : Equiv.Perm J) (e : b = a.map σ) (p : Local U a)
    {v : List (Vec K a)} (h : Reach p.tree v) :
    Reach (moveLocal σ e p).tree (v.map (relabel σ e)) := by
  induction h with
  | root => exact .root
  | @grow v x _ hx ih =>
    rw [List.map_append]
    apply Reach.grow ih
    change p.tree.succ ((v.map (relabel σ e)).map (relabel σ e).symm)
      ((relabel σ e).symm ((relabel σ e) x))
    simpa [List.map_map,Function.comp_def] using hx

variable {hu : Measure U}

def move (σ : Equiv.Perm J) (p : Global hu J) : Global hu J :=
  ⟨p.order.map σ, p.nodup.map σ.injective, moveLocal σ rfl p.cond⟩

theorem move_as (σ : Equiv.Perm J) (p : Global hu J) (e : b = p.order.map σ) :
    move σ p = ⟨b,e.symm ▸ p.nodup.map σ.injective,moveLocal σ e p.cond⟩ := by
  subst b
  rfl

theorem move_inv (σ : Equiv.Perm J) (p : Global hu J) : move σ.symm (move σ p) = p := by
  have h : p.order = (move σ p).order.map σ.symm := by
    change p.order = (p.order.map σ).map σ.symm
    simp [List.map_map,Function.comp_def]
  rw [move_as _ _ h]
  suffices he : moveLocal σ.symm h (move σ p).cond = p.cond by rw [he]
  have e : p.order = (p.order.map σ).map σ.symm := h
  let R := (relabel σ (a := p.order) (K := K) rfl)
  let S := (relabel σ.symm (K := K) e)
  have rs : (S : _ → _) ∘ R = id := by
    funext v i
    apply congrArg v
    exact Subtype.ext (σ.symm_apply_apply _)
  have sr : (R.symm : _ → _) ∘ S.symm = id := by
    funext v i
    apply congrArg v
    exact Subtype.ext (σ.symm_apply_apply _)
  have stem : (p.cond.stem.map R).map S = p.cond.stem := by rw [List.map_map,rs,List.map_id]
  have tree : (moveLocal σ.symm h (move σ p).cond).tree = p.cond.tree := by
    have ext : ∀ x y : Tree (product U p.order), x.succ = y.succ → x = y := by
      rintro ⟨s,hx⟩ ⟨t,hy⟩ he
      cases he
      rfl
    apply ext
    funext v x
    change p.cond.tree.succ ((v.map S.symm).map R.symm) ((R.symm ∘ S.symm) x) = _
    rw [List.map_map,sr,List.map_id]
    rfl
  exact congr (congrArg Condition.mk stem) tree

theorem below_iff (hu : Measure U) (ha : a.Nodup) (ba : b.Sublist a)
    (p : Local U a) (q : Local U b) :
    Extends (projectTo hu ha ba p) q ↔
      ∃ v, p.stem.map (restrict ba) = q.stem ++ v ∧
        ∀ s, Reach p.tree s → Reach q.tree (v ++ s.map (restrict ba)) := by
  constructor
  · rintro ⟨v,hv,_,h⟩
    exact ⟨v,hv,fun s hs => h _ ((project_reach _ _ _ _ _).mpr ⟨s,hs,rfl⟩)⟩
  · rintro ⟨v,hv,h⟩
    refine ⟨v,hv,by simpa using h [] .root,?_⟩
    intro s hs
    obtain ⟨t,ht,rfl⟩ := (project_reach _ _ _ _ _).mp hs
    exact h t ht

theorem move_mono (σ : Equiv.Perm J) {p q : Global hu J} (h : p ≤ q) :
    move σ p ≤ move σ q := by
  obtain ⟨ba,hba⟩ := h
  obtain ⟨v,hv,h⟩ := (below_iff hu p.nodup ba p.cond q.cond).mp hba
  let R := relabel σ (a := p.order) (K := K) rfl
  let S := relabel σ (a := q.order) (K := K) rfl
  refine ⟨ba.map σ,(below_iff _ _ _ _ _).mpr ⟨v.map S,?_,?_⟩⟩
  · have e : (restrict (ba.map σ)) ∘ R = (S : _ → _) ∘ restrict ba := rfl
    change (p.cond.stem.map R).map (restrict (ba.map σ)) = q.cond.stem.map S ++ v.map S
    rw [List.map_map,e,← List.map_map,hv,List.map_append]
  · intro s hs
    have ht := reach_pull (relabel_preserves σ (a := p.order) (b := p.order.map σ) rfl)
      (T := p.cond.tree) hs
    have he : restrict (ba.map σ) = (S : _ → _) ∘ restrict ba ∘ (R.symm : _ → _) := by
      funext f i
      apply congrArg f
      exact Subtype.ext (σ.apply_symm_apply _).symm
    have h' := move_reach σ (b := q.order.map σ) rfl q.cond (h _ ht)
    rw [List.map_append,List.map_map,List.map_map] at h'
    rw [he]; exact h'

def rename (σ : Equiv.Perm J) : Global hu J ≃o Global hu J where
  toFun := move σ
  invFun := move σ.symm
  left_inv := move_inv σ
  right_inv := move_inv σ.symm
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      change move σ p ≤ move σ q at h
      have e := move_mono σ.symm h
      rw [move_inv,move_inv] at e
      exact e
    · exact move_mono σ

theorem rename_order (σ : Equiv.Perm J) (p : Global hu J) :
    (rename σ p).order = p.order.map σ := rfl

theorem rename_fixed (σ : Equiv.Perm J) (p : Global hu J) (h : b.Sublist p.order)
    (h' : b.Sublist (rename σ p).order) (fix : ∀ i ∈ b, σ i = i) :
    Extends (projectTo hu (rename σ p).nodup h' (rename σ p).cond)
      (projectTo hu p.nodup h p.cond) ∧
    Extends (projectTo hu p.nodup h p.cond)
      (projectTo hu (rename σ p).nodup h' (rename σ p).cond) := by
  let R := relabel σ (a := p.order) (K := K) rfl
  have comm : (restrict h' : Vec K (rename σ p).order → _) ∘ R = restrict h := by
    funext f i
    apply congrArg f
    exact Subtype.ext (σ.symm_apply_eq.mpr (fix i i.property).symm)
  have comm' : restrict h ∘ (R.symm : _ → _) = restrict h' := by
    rw [← comm]
    funext f
    exact congrArg (restrict h') (R.apply_symm_apply f)
  apply same_paths
  · change (p.cond.stem.map R).map (restrict h') = p.cond.stem.map (restrict h)
    rw [List.map_map,comm]
  · intro v
    rw [project_reach,project_reach]
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' := reach_pull (relabel_preserves σ (a := p.order) (b := p.order.map σ) rfl)
        (T := p.cond.tree) ht
      refine ⟨t.map R.symm,ht',?_⟩
      rw [List.map_map,comm']
    · rintro ⟨t,ht,rfl⟩
      refine ⟨t.map R,move_reach σ (b := p.order.map σ) rfl p.cond ht,?_⟩
      rw [List.map_map,comm]
end Renaming
end Global
end Berkeley.Projection


namespace Berkeley.Projection.Global
open Prikry
variable {J K V : Type*} [DecidableEq J] {U : (K → Prop) → Prop} {hu : Measure U}

/-! The names for rows are represented by their occurrence relation on
conditions and checked pairs. A fiber name collects row names at the top
condition. These are external, typed names. -/

theorem rename_entry (σ : Equiv.Perm J) {p : Global hu J} {i : J} {n : Nat} {x : K}
    (h : Entry p i n x) : Entry (rename σ p) (σ i) n x := by
  obtain ⟨hi,f,hf,rfl⟩ := h
  have hσ : σ i ∈ p.order.map σ := List.mem_map_of_mem hi
  let R := relabel σ (K := K) (a := p.order) rfl
  refine ⟨hσ,R f,?_,?_⟩
  · change (p.cond.stem.map R)[n]? = some (R f)
    rw [List.getElem?_map,hf]
    rfl
  · apply congrArg f
    exact Subtype.ext (σ.symm_apply_apply _)

abbrev RowName (hu : Measure U) (J : Type*) [DecidableEq J] :=
  Global hu J → Nat → K → Prop

def rowName (hu : Measure U) (i : J) : RowName hu J :=
  fun p n x => Entry p i n x

def act (σ : Equiv.Perm J) (R : RowName hu J) : RowName hu J :=
  fun p => R ((rename σ).symm p)

theorem act_row (hu : Measure U) (σ : Equiv.Perm J) (i : J) :
    act σ (rowName hu i) = rowName hu (σ i) := by
  funext p n x
  apply propext
  constructor
  · intro h
    have h' := rename_entry σ (p := (rename σ).symm p) (i := i) (n := n) (x := x) h
    rwa [OrderIso.apply_symm_apply] at h'
  · intro h
    have h' := rename_entry σ.symm (p := p) (i := σ i) (n := n) (x := x) h
    rw [σ.symm_apply_apply] at h'
    exact h'

theorem row_support (hu : Measure U) (σ : Equiv.Perm J) {i : J} (h : σ i = i) :
    act σ (rowName hu i) = rowName hu i := by rw [act_row,h]

def fiberName (hu : Measure U) (π : J → V) (v : V) : Set (RowName hu J) :=
  {R | ∃ i, π i = v ∧ R = rowName hu i}

theorem act_fiber (hu : Measure U) (π : J → V) (σ : Equiv.Perm J)
    (g : Equiv.Perm V) (over : ∀ i, π (σ i) = g (π i)) (v : V) :
    act σ '' fiberName hu π v = fiberName hu π (g v) := by
  apply Set.ext
  intro R
  constructor
  · rintro ⟨_,⟨i,rfl,rfl⟩,rfl⟩
    exact ⟨σ i,over i,act_row hu σ i⟩
  · rintro ⟨i,hi,rfl⟩
    have e := over (σ.symm i)
    rw [σ.apply_symm_apply,hi] at e
    exact ⟨_,⟨σ.symm i,(g.injective e).symm,rfl⟩,by rw [act_row,σ.apply_symm_apply]⟩

/-- Any one coordinate over v supports the whole family of rows over v. -/
theorem fiber_support (hu : Measure U) (π : J → V) (σ : Equiv.Perm J)
    (g : Equiv.Perm V) (over : ∀ i, π (σ i) = g (π i)) {i : J} (h : σ i = i) :
    act σ '' fiberName hu π (π i) = fiberName hu π (π i) := by
  have fix := over i
  rw [h] at fix
  rw [act_fiber hu π σ g over, ←fix]

def value (H : Set (Global hu J)) (R : RowName hu J) : Set (Nat × K) :=
  {z | ∃ p ∈ H, R p z.1 z.2}

def copy (H : Set (Global hu J)) (π : J → V) (v : V) : Set (Set (Nat × K)) :=
  value H '' fiberName hu π v

theorem copy_nonempty (H : Set (Global hu J)) (π : J → V)
    (surj : Function.Surjective π) (v : V) : (copy H π v).Nonempty := by
  obtain ⟨i,rfl⟩ := surj v
  exact ⟨_,_,⟨i,rfl,rfl⟩,rfl⟩

/-- In the case J = V × ℕ and π = Prod.fst this gives the pairwise
disjoint sets of rows used as the copied vertices. -/
theorem copy_distinct {H : Set (Global hu J)}
    (directed : ∀ p ∈ H, ∀ q ∈ H, ∃ r ∈ H, r ≤ p ∧ r ≤ q)
    (entries : ∀ i n, ∃ p ∈ H, ∃ x, Entry p i n x)
    (diff : ∀ i j, i ≠ j → ∃ p ∈ H, ∃ n x y, Entry p i n x ∧ Entry p j n y ∧ x ≠ y)
    (π : J → V) {v w : V} {r : Set (Nat × K)}
    (rv : r ∈ copy H π v) (rw' : r ∈ copy H π w) : v = w := by
  obtain ⟨f,hf,graph⟩ := generic_rows directed entries diff
  obtain ⟨_,⟨i,rfl,rfl⟩,rfl⟩ := rv
  obtain ⟨_,⟨j,rfl,rfl⟩,e⟩ := rw'
  apply congrArg π
  apply hf
  funext n
  apply (graph i n (f j n)).mpr
  have mem : (n,f j n) ∈ value H (rowName hu j) := (graph j n _).mp rfl
  rw [e] at mem
  exact mem

end Berkeley.Projection.Global
