import Init

/-!
# Sections 5–6. Tensor measures and uniform direct decision

This is the combinatorial statement in the ambient type theory. The domain K,
its predicates, the natural numbers and all trees here are ambient objects.
Instantiating this statement inside a possibly ill-founded ground model would
also require internal coding and definability arguments.

The tree of a condition is represented by its successor predicates. Only
predicates at reachable nodes affect the order. At all other nodes one
can use the total predicate. A regular family is a family of regular open
sets of conditions, e.g. the positive membership values of a subset name.
-/

namespace Berkeley.Prikry

universe u v w
variable {K : Type u} {L : Type v} {C : Type w}
variable {U : (K → Prop) → Prop} {V : (L → Prop) → Prop}

/-- Countably complete ultrafilter, written as a quantifier. -/
structure Measure (U : (K → Prop) → Prop) : Prop where
  top : U (fun _ => True)
  witness : ∀ {P}, U P → ∃ x, P x
  mono : ∀ {P Q}, U P → (∀ x, P x → Q x) → U Q
  inter : ∀ {P Q}, U P → U Q → U (fun x => P x ∧ Q x)
  countable : ∀ P : Nat → K → Prop, (∀ n, U (P n)) → U (fun x => ∀ n, P n x)
  ultra : ∀ P, U P ∨ U (fun x => ¬ P x)

/-- All maps into C have a large fiber. -/
def Homogeneous (U : (K → Prop) → Prop) (C : Type w) : Prop :=
  ∀ f : K → C, ∃ c, U (fun x => f x = c)

structure Tree (U : (K → Prop) → Prop) where
  succ : List K → K → Prop
  large : ∀ v, U (succ v)

inductive Reach (T : Tree U) : List K → Prop
  | root : Reach T []
  | grow {v x} : Reach T v → T.succ v x → Reach T (v ++ [x])

structure Condition (U : (K → Prop) → Prop) where
  stem : List K
  tree : Tree U

def Extends (q p : Condition U) : Prop :=
  ∃ v, q.stem = p.stem ++ v ∧ Reach p.tree v ∧
    ∀ z, Reach q.tree z → Reach p.tree (v ++ z)

structure Regular {D : Type v} (f : Condition U → D → Prop) : Prop where
  downward : ∀ {p q d}, Extends q p → f p d → f q d
  regular : ∀ p d, (∀ q, Extends q p → ∃ r, Extends r q ∧ f r d) → f p d

theorem Extends.refl (p : Condition U) : Extends p p :=
  ⟨[], (List.append_nil _).symm, .root, fun _ h => h⟩

theorem Extends.trans {r q p : Condition U} (hr : Extends r q) (hq : Extends q p) :
    Extends r p := by
  obtain ⟨x, hx, hx', hx''⟩ := hr
  obtain ⟨y, hy, _, hy''⟩ := hq
  refine ⟨y ++ x, by rw [hx, hy, List.append_assoc], hy'' x hx', ?_⟩
  intro z h
  rw [List.append_assoc]
  exact hy'' _ (hx'' z h)

theorem unique_color (hu : Measure U) {f : K → C} {a b : C}
    (ha : U (fun x => f x = a)) (hb : U (fun x => f x = b)) : a = b := by
  obtain ⟨_, h, k⟩ := hu.witness (hu.inter ha hb)
  exact h.symm.trans k

def product (U : (K → Prop) → Prop) (V : (L → Prop) → Prop)
    (P : K × L → Prop) : Prop := U (fun x => V (fun y => P (x, y)))

theorem measure_product (hu : Measure U) (hv : Measure V) : Measure (product U V) where
  top := hu.mono hu.top (fun _ _ => hv.top)
  witness := by
    intro P h
    obtain ⟨x, hx⟩ := hu.witness h
    obtain ⟨y, hy⟩ := hv.witness hx
    exact ⟨(x, y), hy⟩
  mono := by
    intro P Q h e
    exact hu.mono h (fun x hx => hv.mono hx (fun y => e (x, y)))
  inter := by
    intro P Q h k
    exact hu.mono (hu.inter h k) (fun _ hh => hv.inter hh.1 hh.2)
  countable := by
    intro P h
    exact hu.mono (hu.countable (fun n x => V (fun y => P n (x, y))) h)
      (fun x hx => hv.countable (fun n y => P n (x, y)) hx)
  ultra := by
    intro P
    rcases hu.ultra (fun x => V (fun y => P (x, y))) with h | h
    · exact Or.inl h
    · exact Or.inr (hu.mono h (fun x hx => (hv.ultra _).resolve_left hx))

/-- The fiber color chosen in each section is unique by unique_color. -/
theorem homogeneous_product (hu : Measure U)
    (hc : Homogeneous U C) (hd : Homogeneous V C) : Homogeneous (product U V) C := by
  intro f
  let g := fun x => Classical.choose (hd (fun y => f (x, y)))
  obtain ⟨c, h⟩ := hc g
  refine ⟨c, hu.mono h ?_⟩
  intro x hx
  rw [← hx]
  exact Classical.choose_spec (hd (fun y => f (x, y)))

/-- Iterate the ordered product, with the first coordinate outermost. -/
def Block (K : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => K × Block K n

def tensor (U : (K → Prop) → Prop) : (n : Nat) → (Block K n → Prop) → Prop
  | 0 => fun P => P PUnit.unit
  | n + 1 => product U (tensor U n)

theorem measure_tensor (hu : Measure U) (n : Nat) : Measure (tensor U n) := by
  induction n with
  | zero =>
    exact ⟨True.intro, fun h => ⟨PUnit.unit, h⟩, fun h e => e _ h,
      fun h k => And.intro h k, fun _ h => h, fun P => Classical.em (P PUnit.unit)⟩
  | succ n ih => exact measure_product hu ih

theorem homogeneous_tensor (hu : Measure U) (hc : Homogeneous U C) (n : Nat) :
    Homogeneous (tensor U n) C := by
  induction n with
  | zero => exact fun f => ⟨f PUnit.unit, rfl⟩
  | succ n ih => exact homogeneous_product hu hc ih

/-- A selection of coordinates in the inherited order. -/
inductive Selection : Nat → Nat → Type
  | nil : Selection 0 0
  | keep {n m} : Selection n m → Selection (n+1) (m+1)
  | drop {n m} : Selection n m → Selection (n+1) m

def restrict {n m : Nat} (s : Selection n m) : Block K n → Block K m :=
  match s with
  | .nil => id
  | .keep t => fun x => (x.1, restrict t x.2)
  | .drop t => fun x => restrict t x.2

theorem marginal (hu : Measure U) {n m : Nat} (s : Selection n m) (P : Block K m → Prop) :
    tensor U n (fun z => P (restrict s z)) ↔ tensor U m P := by
  induction s with
  | nil => exact Iff.rfl
  | @keep n m t ih =>
    change U (fun x => tensor U n (fun y => P (x, restrict t y))) ↔
      U (fun x => tensor U m (fun y => P (x, y)))
    exact ⟨fun h => hu.mono h (fun x => (ih (fun y => P (x, y))).mp),
           fun h => hu.mono h (fun x => (ih (fun y => P (x, y))).mpr)⟩
  | @drop n m t ih =>
    change U (fun _ => tensor U n (fun y => P (restrict t y))) ↔ tensor U m P
    constructor
    · intro h
      obtain ⟨_, hx⟩ := hu.witness h
      exact (ih P).mp hx
    · exact fun h => hu.mono hu.top (fun _ _ => (ih P).mpr h)

/-- If all successor sets shrink, the set of reachable paths shrinks. -/
theorem Reach.mono {S T : Tree U} {v : List K} (h : Reach S v)
    (hs : ∀ t x, S.succ t x → T.succ t x) : Reach T v := by
  induction h with
  | root => exact .root
  | grow _ hx ih => exact .grow ih (hs _ _ hx)

/-- The unique large color remaining n steps beyond v, computed backwards. -/
noncomputable def dominant (hc : Homogeneous U C) (f : List K → C) :
    Nat → List K → C
  | 0, v => f v
  | n + 1, v => Classical.choose (hc (fun x => dominant hc f n (v ++ [x])))

theorem dominant_large (hc : Homogeneous U C) (f : List K → C) (n : Nat) (v : List K) :
    U (fun x => dominant hc f n (v ++ [x]) = dominant hc f (n + 1) v) :=
  Classical.choose_spec (hc (fun x => dominant hc f n (v ++ [x])))

/-- Simultaneously keep only paths that follow all the dominant colors.
The single countable intersection at each node handles all depths. -/
theorem level_thinning (hu : Measure U) (hc : Homogeneous U C) (T : Tree U)
    (f : List K → C) :
    ∃ S : Tree U, (∀ v, Reach S v → Reach T v) ∧
      ∀ v w, Reach S v → Reach S w → v.length = w.length → f v = f w := by
  let S : Tree U := {
    succ := fun v x => T.succ v x ∧ ∀ n, dominant hc f n (v ++ [x]) = dominant hc f (n+1) v
    large := fun v => hu.inter (T.large v)
      (hu.countable (fun n x => dominant hc f n (v ++ [x]) = dominant hc f (n+1) v)
        (fun n => dominant_large hc f n v)) }
  have invariant (v : List K) (hv : Reach S v) (n : Nat) :
      dominant hc f n v = dominant hc f (v.length + n) [] := by
    induction hv generalizing n with
    | root => rw [List.length_nil, Nat.zero_add]
    | @grow v x _ hx ih =>
      rw [hx.2 n, ih (n+1), List.length_append, List.length_singleton,
        Nat.add_assoc, Nat.add_comm 1 n]
  refine ⟨S, fun _ h => h.mono (fun _ _ hx => hx.1), ?_⟩
  intro v w hv hw eq
  exact (invariant v hv 0).trans (by rw [eq, ← invariant w hw 0]; rfl)

/-- Two conditions with the same stem admit a common direct refinement. -/
theorem compatible (hu : Measure U) {p q : Condition U} (eq : p.stem = q.stem) :
    ∃ r, Extends r p ∧ Extends r q := by
  let S : Tree U := {
    succ := fun v x => p.tree.succ v x ∧ q.tree.succ v x
    large := fun v => hu.inter (p.tree.large v) (q.tree.large v) }
  exact ⟨⟨p.stem,S⟩,
    ⟨[], (List.append_nil _).symm, .root, fun _ h => h.mono (fun _ _ hx => hx.1)⟩,
    ⟨[], eq.trans (List.append_nil _).symm, .root, fun _ h => h.mono (fun _ _ hx => hx.2)⟩⟩

/-- A reachable path can be made part of the stem. -/
theorem enter (p : Condition U) {v : List K} (h : Reach p.tree v) :
    ∃ q, Extends q p ∧ q.stem = p.stem ++ v := by
  let S : Tree U := {
    succ := fun t => p.tree.succ (v ++ t)
    large := fun t => p.tree.large (v ++ t) }
  refine ⟨⟨p.stem ++ v,S⟩, ⟨v,rfl,h,?_⟩, rfl⟩
  intro z hz
  change Reach S z at hz
  induction hz with
  | root => rw [List.append_nil]; exact h
  | grow _ hx ih => rw [← List.append_assoc]; exact .grow ih hx

theorem lengthen (hu : Measure U) (p : Condition U) (n : Nat) :
    ∃ q, Extends q p ∧ q.stem.length = p.stem.length + n := by
  induction n with
  | zero => exact ⟨p,.refl p,rfl⟩
  | succ n ih =>
    obtain ⟨q,hq,eq⟩ := ih
    obtain ⟨x,hx⟩ := hu.witness (q.tree.large [])
    obtain ⟨r,hr,e⟩ := enter q (.grow .root hx)
    exact ⟨r,hr.trans hq,by rw [e, List.length_append, eq]; rfl⟩

variable {D : Type v}

/-- A negative decision is the regular-open complement of the positive one. -/
def Negative (f : Condition U → D → Prop) (p : Condition U) (d : D) : Prop :=
  ∀ r, Extends r p → ¬ f r d

/-- Color each stem by its available direct decisions. Testing arbitrary
trees with that stem is equivalent to testing only subtrees of a given
continuation tree, by same-stem compatibility and downward closure. -/
noncomputable def color (f : Condition U → D → Prop) (s : List K) (d : D) : Option Bool := by
  classical
  exact if ∃ p, p.stem = s ∧ f p d then some true
    else if ∃ p, p.stem = s ∧ Negative f p d then some false else none

theorem color_positive {f : Condition U → D → Prop} {p : Condition U} {d : D}
    (hp : f p d) : color f p.stem d = some true := by
  classical
  exact if_pos (show ∃ q, q.stem = p.stem ∧ f q d from ⟨p,rfl,hp⟩)

theorem color_negative (hu : Measure U) {f : Condition U → D → Prop} (hf : Regular f)
    {p : Condition U} {d : D} (hp : Negative f p d) :
    color f p.stem d = some false := by
  classical
  have nonePos : ¬ ∃ q, q.stem = p.stem ∧ f q d := by
    rintro ⟨q,eq,hq⟩
    obtain ⟨r,hr,hr'⟩ := compatible hu eq
    exact hp r hr' (hf.downward hr hq)
  unfold color
  rw [if_neg nonePos, if_pos (show ∃ q, q.stem = p.stem ∧ Negative f q d from ⟨p,rfl,hp⟩)]

/-- A direct refinement on which equal stem lengths have equal colors. -/
theorem homogenize (hu : Measure U) (hc : Homogeneous U (D → Option Bool))
    (f : Condition U → D → Prop) (p : Condition U) :
    ∃ q, Extends q p ∧ q.stem = p.stem ∧
      ∀ a b, Extends a q → Extends b q → a.stem.length = b.stem.length →
        color f a.stem = color f b.stem := by
  obtain ⟨S,hS,hc'⟩ := level_thinning hu hc p.tree (fun v => color f (p.stem ++ v))
  refine ⟨⟨p.stem,S⟩, ⟨[],(List.append_nil _).symm,.root,hS⟩, rfl, ?_⟩
  rintro a b ⟨v,e,hv,_⟩ ⟨w,e',hw,_⟩ h
  rw [e,e'] at h ⊢
  rw [List.length_append,List.length_append] at h
  exact hc' v w hv hw (Nat.add_left_cancel h)

/-- Opposite answers cannot occur below the same thinned tree. Extend
both decisions to a common length, where their colors have to agree. -/
theorem uniform (hu : Measure U) {f : Condition U → D → Prop} (hf : Regular f)
    {p : Condition U}
    (hm : ∀ a b, Extends a p → Extends b p → a.stem.length = b.stem.length →
      color f a.stem = color f b.stem)
    {d : D} {a b : Condition U} (ha : Extends a p) (hb : Extends b p)
    (hpos : f a d) (hneg : Negative f b d) : False := by
  obtain ⟨a',ha',ea⟩ := lengthen hu a b.stem.length
  obtain ⟨b',hb',eb⟩ := lengthen hu b a.stem.length
  have eq := congrFun (hm a' b' (ha'.trans ha) (hb'.trans hb)
    (by rw [ea,eb,Nat.add_comm])) d
  have hneg' : Negative f b' d := fun r hr => hneg r (hr.trans hb')
  rw [color_positive (hf.downward ha' hpos), color_negative hu hf hneg'] at eq
  contradiction

/-- Lemma 6, in regular-open form. For an arbitrary D-indexed family of
Boolean values, the conditions deciding *all* entries are directly dense.
The common answer Y is the set of possible positive decisions below q.
No family of witnessing trees indexed by D is selected. -/
theorem no_new_subsets (hu : Measure U) (hc : Homogeneous U (D → Option Bool))
    (f : Condition U → D → Prop) (hf : Regular f) (p : Condition U) :
    ∃ q : Condition U, Extends q p ∧ q.stem = p.stem ∧ ∃ Y : D → Prop,
      ∀ d, (Y d ↔ f q d) ∧ (¬ Y d → ∀ r, Extends r q → ¬ f r d) := by
  obtain ⟨q,hq,eq,hm⟩ := homogenize hu hc f p
  let Y := fun d => ∃ a, Extends a q ∧ f a d
  refine ⟨q,hq,eq,Y,fun d => ⟨⟨?_,fun h => ⟨q,.refl q,h⟩⟩,?_⟩⟩
  · rintro ⟨a,ha,hpos⟩
    apply hf.regular
    intro b hb
    apply Classical.byContradiction
    intro hn
    exact uniform hu hf hm ha hb hpos (fun r hr h => hn ⟨r,hr,h⟩)
  · exact fun hn r hr h => hn ⟨r,hr,h⟩

/-- The finite ordered coordinate version of Lemma 6. -/
theorem tensor_no_new_subsets (hu : Measure U) (hc : Homogeneous U (D → Option Bool))
    (n : Nat) (f : Condition (tensor U n) → D → Prop) (hf : Regular f)
    (p : Condition (tensor U n)) :
    ∃ q : Condition (tensor U n), Extends q p ∧ q.stem = p.stem ∧ ∃ Y : D → Prop,
      ∀ d, (Y d ↔ f q d) ∧ (¬ Y d → ∀ r, Extends r q → ¬ f r d) :=
  no_new_subsets (measure_tensor hu n) (homogeneous_tensor hu hc n) f hf p

end Berkeley.Prikry
