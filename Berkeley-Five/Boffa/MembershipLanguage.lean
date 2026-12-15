import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Nat.Notation

/-!
# Pure first-order membership language and the full ZF schemes

The carrier and membership relation below are arbitrary. They are not Lean's
well-founded `ZFSet`, and no transitivity or external well-foundedness is
assumed. Formulas contain equality and membership, with falsity, implication,
and universal quantification as logical primitives. In particular there is no
automorphism symbol in Separation or Replacement.

`ZFModel` is a predicate asserting the usual ZF axioms and every standard
first-order instance of Separation and Replacement. Defining this predicate
does not assert that a model exists. The formulas here are the external
first-order syntax; a ground model's own nonstandard formula codes and its
internal satisfaction relation require a later, separate formalization.
-/

namespace Boffa.MembershipLanguage

universe u v

/-- Pure membership formulas with at most `n` free variables. A binder adds a
new variable at index zero and shifts the existing variables up by one. -/
inductive Formula : ℕ → Type where
  | falsum {n : ℕ} : Formula n
  | equal {n : ℕ} : Fin n → Fin n → Formula n
  | member {n : ℕ} : Fin n → Fin n → Formula n
  | implies {n : ℕ} : Formula n → Formula n → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n

variable {M : Type u} {N : Type v}

/-- Extend a valuation by a newly bound variable in position zero. -/
def extend {n : ℕ} (x : M) (env : Fin n → M) : Fin (n + 1) → M :=
  Fin.cases x env

/-- Ordinary first-order satisfaction over any binary membership relation. -/
def Realize (E : M → M → Prop) : {n : ℕ} → Formula n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, env => env i = env j
  | _, .member i j, env => E (env i) (env j)
  | _, .implies p q, env => Realize E p env → Realize E q env
  | _, .all p, env => ∀ x : M, Realize E p (extend x env)

/-- Definitional abbreviation for first-order negation. -/
def Formula.neg {n : ℕ} (p : Formula n) : Formula n :=
  .implies p .falsum

/-- Definitional abbreviation for first-order existential quantification. -/
def Formula.exists_ {n : ℕ} (p : Formula (n + 1)) : Formula n :=
  Formula.neg (Formula.all (Formula.neg p))

@[simp]
theorem realize_neg {E : M → M → Prop} {n : ℕ} (p : Formula n) (env : Fin n → M) :
    Realize E p.neg env ↔ ¬ Realize E p env := by
  rfl

@[simp]
theorem realize_exists {E : M → M → Prop} {n : ℕ}
    (p : Formula (n + 1)) (env : Fin n → M) :
    Realize E p.exists_ env ↔ ∃ x : M, Realize E p (extend x env) := by
  classical
  change (¬ ∀ x : M, ¬ Realize E p (extend x env)) ↔
    ∃ x : M, Realize E p (extend x env)
  simp only [not_forall, not_not]

/-- Extensional inclusion inside a membership structure. -/
def Subset (E : M → M → Prop) (a b : M) : Prop :=
  ∀ x : M, E x a → E x b

/-- `p` is the power set of `a` according to the structure's own membership.
The quantifier over possible subsets ranges over its carrier `M`. -/
def IsPowerset (E : M → M → Prop) (a p : M) : Prop :=
  ∀ x : M, E x p ↔ Subset E x a

/-- The full Separation schema in the pure membership language. The index
`n` allows an arbitrary finite list of parameters. -/
def Separation (E : M → M → Prop) : Prop :=
  ∀ (n : ℕ) (p : Formula (n + 1)) (env : Fin n → M) (a : M),
    ∃ b : M, ∀ x : M,
      E x b ↔ E x a ∧ Realize E p (extend x env)

/-- The full functional Replacement schema. In `p`, the input is variable
zero, the output is variable one, and the old parameters follow them. -/
def Replacement (E : M → M → Prop) : Prop :=
  ∀ (n : ℕ) (p : Formula ((n + 1) + 1)) (env : Fin n → M) (a : M),
    (∀ x : M, E x a → ∃! y : M, Realize E p (extend x (extend y env))) →
    ∃ b : M, ∀ y : M,
      E y b ↔ ∃ x : M, E x a ∧ Realize E p (extend x (extend y env))

/-- Ordinary ZF, with the complete Separation and Replacement schemes.
Empty Set is included explicitly. No Choice axiom is included. -/
structure ZFModel (E : M → M → Prop) : Prop where
  extensionality : ∀ a b : M, (∀ x : M, E x a ↔ E x b) → a = b
  empty_set : ∃ e : M, ∀ x : M, ¬ E x e
  pairing : ∀ a b : M, ∃ p : M, ∀ x : M, E x p ↔ x = a ∨ x = b
  union : ∀ a : M, ∃ b : M, ∀ x : M, E x b ↔ ∃ y : M, E y a ∧ E x y
  power_set : ∀ a : M, ∃ p : M, IsPowerset E a p
  infinity : ∃ i e : M,
    (∀ x : M, ¬ E x e) ∧ E e i ∧
      ∀ x : M, E x i → ∃ s : M,
        (∀ y : M, E y s ↔ E y x ∨ y = x) ∧ E s i
  separation : Separation E
  replacement : Replacement E
  foundation : ∀ a : M, (∃ x : M, E x a) →
    ∃ x : M, E x a ∧ ∀ y : M, E y x → ¬ E y a

/-- An isomorphism of membership structures. This is external model data;
the map is not part of the syntax of `Formula`. -/
structure MembershipIso (E : M → M → Prop) (F : N → N → Prop) where
  toEquiv : M ≃ N
  map_mem : ∀ x y : M, F (toEquiv x) (toEquiv y) ↔ E x y

/-- Mapping an extended valuation is the same as extending its mapped tail. -/
theorem map_extend {n : ℕ} (f : M → N) (x : M) (env : Fin n → M) :
    (fun i => f (extend x env i)) = extend (f x) (fun i => f (env i)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

/-- A membership isomorphism preserves every formula of the pure membership
language, including formulas with arbitrary finite parameter lists. -/
theorem realize_iso {E : M → M → Prop} {F : N → N → Prop}
    (f : MembershipIso E F) {n : ℕ} (p : Formula n) (env : Fin n → M) :
    Realize F p (fun i => f.toEquiv (env i)) ↔ Realize E p env := by
  induction p with
  | falsum => exact Iff.rfl
  | equal i j =>
      exact ⟨fun h => f.toEquiv.injective h, fun h => congrArg f.toEquiv h⟩
  | member i j => exact f.map_mem (env i) (env j)
  | implies p q ihp ihq =>
      exact imp_congr (ihp env) (ihq env)
  | all p ih =>
      constructor
      · intro h x
        apply (ih (extend x env)).mp
        simpa only [map_extend] using h (f.toEquiv x)
      · intro h y
        obtain ⟨x, rfl⟩ := f.toEquiv.surjective y
        simpa only [map_extend] using (ih (extend x env)).mpr (h x)

/-- Internal subset inclusion is preserved by a membership isomorphism. -/
theorem subset_iso {E : M → M → Prop} {F : N → N → Prop}
    (f : MembershipIso E F) (a b : M) :
    Subset E a b ↔ Subset F (f.toEquiv a) (f.toEquiv b) := by
  constructor
  · intro h z hza
    obtain ⟨x, rfl⟩ := f.toEquiv.surjective z
    exact (f.map_mem x b).mpr (h x ((f.map_mem x a).mp hza))
  · intro h x hxa
    exact (f.map_mem x b).mp (h (f.toEquiv x) ((f.map_mem x a).mpr hxa))

/-- An isomorphism sends an internal power set to the internal power set of
the image. This does not replace internal subsets with all Lean predicates. -/
theorem powerset_iso {E : M → M → Prop} {F : N → N → Prop}
    (f : MembershipIso E F) {a p : M} (hp : IsPowerset E a p) :
    IsPowerset F (f.toEquiv a) (f.toEquiv p) := by
  intro z
  obtain ⟨x, rfl⟩ := f.toEquiv.surjective z
  exact (f.map_mem x p).trans ((hp x).trans (subset_iso f x a))

/-- Extensionality proves uniqueness of a structure's internal power set. -/
theorem powerset_unique {E : M → M → Prop} (hZF : ZFModel E)
    {a p q : M} (hp : IsPowerset E a p) (hq : IsPowerset E a q) :
    p = q := by
  apply hZF.extensionality
  intro x
  exact (hp x).trans (hq x).symm

/-- Each internal power set exists uniquely in a ZF structure. -/
theorem exists_unique_powerset {E : M → M → Prop} (hZF : ZFModel E) (a : M) :
    ∃! p : M, IsPowerset E a p := by
  obtain ⟨p, hp⟩ := hZF.power_set a
  exact ⟨p, hp, fun q hq => powerset_unique hZF hq hp⟩

/-- Extensionality also makes every Separation instance unique. -/
theorem exists_unique_separation {E : M → M → Prop} (hZF : ZFModel E)
    (n : ℕ) (p : Formula (n + 1)) (env : Fin n → M) (a : M) :
    ∃! b : M, ∀ x : M, E x b ↔ E x a ∧ Realize E p (extend x env) := by
  obtain ⟨b, hb⟩ := hZF.separation n p env a
  refine ⟨b, hb, ?_⟩
  intro c hc
  apply hZF.extensionality
  intro x
  exact (hc x).trans (hb x).symm

end Boffa.MembershipLanguage
