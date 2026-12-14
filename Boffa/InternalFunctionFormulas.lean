import Boffa.InternalSets

/-!
# First-order definitions of internal relations and functions

All predicates below use an arbitrary membership relation. Ordered pairs,
function graphs, their domains, injections, and the internally small partial
function condition are expressed by actual formulas in the existing pure
membership language. Each formula is proved to have exactly its advertised
semantics over every structure; no set-existence, well-foundedness, external
finiteness, or regularity assumption enters these definability results.
-/

namespace Boffa.InternalFunctionFormulas

open MembershipLanguage InternalSets

universe u
variable {M : Type u}

/-- An ordered pair belonging to the internal graph. -/
def Rel (E : M → M → Prop) (f x y : M) : Prop :=
  ∃ z : M, IsOrderedPair E z x y ∧ E z f

/-- Every graph element is an ordered pair with the stated bounds. -/
def IsRelation (E : M → M → Prop) (f A B : M) : Prop :=
  ∀ z : M, E z f → ∃ x : M, E x A ∧ ∃ y : M, E y B ∧ IsOrderedPair E z x y

def IsFunctional (E : M → M → Prop) (f : M) : Prop :=
  ∀ x y z : M, Rel E f x y → Rel E f x z → y = z

def IsPartialFunction (E : M → M → Prop) (f A B : M) : Prop :=
  IsRelation E f A B ∧ IsFunctional E f

def IsFunction (E : M → M → Prop) (f A B : M) : Prop :=
  IsPartialFunction E f A B ∧ ∀ x : M, E x A → ∃ y : M, Rel E f x y

def IsInjection (E : M → M → Prop) (f A B : M) : Prop :=
  IsFunction E f A B ∧ ∀ x y z : M, Rel E f x z → Rel E f y z → x = y

def IsDomain (E : M → M → Prop) (d f : M) : Prop :=
  ∀ x : M, E x d ↔ ∃ y : M, Rel E f x y

/-- Smallness is expressed internally by an injection of the graph domain
into some member of the supplied bound. This definition does not convert
that internal comparison into an ambient cardinal assertion. -/
def IsSmallPartialFunction (E : M → M → Prop) (f A B κ : M) : Prop :=
  IsPartialFunction E f A B ∧ ∃ d : M, IsDomain E d f ∧
    ∃ β : M, E β κ ∧ ∃ e : M, IsInjection E e d β

/-- Explicit argument maps for inserting fixed-arity formulas into a scope. -/
def unaryVars {n : ℕ} (x : Fin n) : Fin 1 → Fin n := fun _ => x

def binaryVars {n : ℕ} (x y : Fin n) : Fin 2 → Fin n :=
  Fin.cases x (fun _ => y)

def ternaryVars {n : ℕ} (x y z : Fin n) : Fin 3 → Fin n :=
  Fin.cases x (Fin.cases y (fun _ => z))

/-- The internal ordered-pair predicate at arbitrary variable slots. -/
def orderedPairAt {n : ℕ} (p x y : Fin n) : Formula n :=
  orderedPairFormula.rename (ternaryVars p x y)

@[simp]
theorem realize_orderedPairAt (E : M → M → Prop) {n : ℕ}
    (p x y : Fin n) (env : Fin n → M) :
    Realize E (orderedPairAt p x y) env ↔ IsOrderedPair E (env p) (env x) (env y) := by
  exact (realize_rename E orderedPairFormula (ternaryVars p x y) env).trans
    (realize_orderedPairFormula E (fun i => env (ternaryVars p x y i)))

/-- Slots `[f,x,y]`: an ordered pair of x and y belongs to f. -/
def relFormula : Formula 3 :=
  ((orderedPairAt 0 2 3).and (Formula.member 0 1)).exists_

@[simp]
theorem realize_relFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E relFormula env ↔ Rel E (env 0) (env 1) (env 2) := by
  simp only [relFormula, realize_exists, realize_and, realize_orderedPairAt, Realize, Rel]
  rfl

def relAt {n : ℕ} (f x y : Fin n) : Formula n :=
  relFormula.rename (ternaryVars f x y)

@[simp]
theorem realize_relAt (E : M → M → Prop) {n : ℕ}
    (f x y : Fin n) (env : Fin n → M) :
    Realize E (relAt f x y) env ↔ Rel E (env f) (env x) (env y) := by
  exact (realize_rename E relFormula (ternaryVars f x y) env).trans
    (realize_relFormula E (fun i => env (ternaryVars f x y i)))

/-- Slots `[f,A,B]`: all members of f are pairs with components in A and B. -/
def relationFormula : Formula 3 :=
  .all ((Formula.member 0 1).implies
    ((Formula.member 0 3).and
      ((Formula.member 0 5).and (orderedPairAt 2 1 0)).exists_).exists_)

@[simp]
theorem realize_relationFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E relationFormula env ↔ IsRelation E (env 0) (env 1) (env 2) := by
  simp only [relationFormula, Realize, realize_exists, realize_and,
    realize_orderedPairAt, IsRelation]
  rfl

/-- Slot `[f]`: any two outputs for one input are equal. -/
def functionalFormula : Formula 1 :=
  .all (.all (.all ((relAt 3 2 1).implies
    ((relAt 3 2 0).implies (.equal 1 0)))))

@[simp]
theorem realize_functionalFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E functionalFormula env ↔ IsFunctional E (env 0) := by
  simp only [functionalFormula, Realize, realize_relAt, IsFunctional]
  rfl

def functionalAt {n : ℕ} (f : Fin n) : Formula n :=
  functionalFormula.rename (unaryVars f)

@[simp]
theorem realize_functionalAt (E : M → M → Prop) {n : ℕ}
    (f : Fin n) (env : Fin n → M) :
    Realize E (functionalAt f) env ↔ IsFunctional E (env f) := by
  exact (realize_rename E functionalFormula (unaryVars f) env).trans
    (realize_functionalFormula E (fun i => env (unaryVars f i)))

/-- Slots `[f,A,B]`: f is a partial function from A to B. -/
def partialFunctionFormula : Formula 3 :=
  relationFormula.and (functionalAt 0)

@[simp]
theorem realize_partialFunctionFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E partialFunctionFormula env ↔ IsPartialFunction E (env 0) (env 1) (env 2) := by
  simp only [partialFunctionFormula, realize_and, realize_relationFormula,
    realize_functionalAt, IsPartialFunction]

def partialFunctionAt {n : ℕ} (f A B : Fin n) : Formula n :=
  partialFunctionFormula.rename (ternaryVars f A B)

@[simp]
theorem realize_partialFunctionAt (E : M → M → Prop) {n : ℕ}
    (f A B : Fin n) (env : Fin n → M) :
    Realize E (partialFunctionAt f A B) env ↔
      IsPartialFunction E (env f) (env A) (env B) := by
  exact (realize_rename E partialFunctionFormula (ternaryVars f A B) env).trans
    (realize_partialFunctionFormula E (fun i => env (ternaryVars f A B i)))

/-- Slots `[f,A,B]`: f is a partial function with every input in A represented. -/
def functionFormula : Formula 3 :=
  partialFunctionFormula.and
    (.all ((Formula.member 0 2).implies (relAt 2 1 0).exists_))

@[simp]
theorem realize_functionFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E functionFormula env ↔ IsFunction E (env 0) (env 1) (env 2) := by
  simp only [functionFormula, realize_and, realize_partialFunctionFormula,
    Realize, realize_exists, realize_relAt, IsFunction]
  rfl

/-- Slots `[f,A,B]`: f is a function whose equal outputs have equal inputs. -/
def injectionFormula : Formula 3 :=
  functionFormula.and
    (.all (.all (.all ((relAt 3 2 0).implies
      ((relAt 3 1 0).implies (.equal 2 1))))))

@[simp]
theorem realize_injectionFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E injectionFormula env ↔ IsInjection E (env 0) (env 1) (env 2) := by
  simp only [injectionFormula, realize_and, realize_functionFormula,
    Realize, realize_relAt, IsInjection]
  rfl

def injectionAt {n : ℕ} (f A B : Fin n) : Formula n :=
  injectionFormula.rename (ternaryVars f A B)

@[simp]
theorem realize_injectionAt (E : M → M → Prop) {n : ℕ}
    (f A B : Fin n) (env : Fin n → M) :
    Realize E (injectionAt f A B) env ↔ IsInjection E (env f) (env A) (env B) := by
  exact (realize_rename E injectionFormula (ternaryVars f A B) env).trans
    (realize_injectionFormula E (fun i => env (ternaryVars f A B i)))

/-- Slots `[d,f]`: d has exactly the inputs of the graph f. -/
def domainFormula : Formula 2 :=
  .all ((Formula.member 0 1).iff (relAt 3 1 0).exists_)

@[simp]
theorem realize_domainFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E domainFormula env ↔ IsDomain E (env 0) (env 1) := by
  simp only [domainFormula, Realize, realize_iff, realize_exists,
    realize_relAt, IsDomain]
  rfl

def domainAt {n : ℕ} (d f : Fin n) : Formula n :=
  domainFormula.rename (binaryVars d f)

@[simp]
theorem realize_domainAt (E : M → M → Prop) {n : ℕ}
    (d f : Fin n) (env : Fin n → M) :
    Realize E (domainAt d f) env ↔ IsDomain E (env d) (env f) := by
  exact (realize_rename E domainFormula (binaryVars d f) env).trans
    (realize_domainFormula E (fun i => env (binaryVars d f i)))

/-- Slots `[f,A,B,κ]`: a partial function whose domain injects into a member
of the supplied internal bound κ. All witnesses are quantified internally. -/
def smallPartialFunctionFormula : Formula 4 :=
  (partialFunctionAt 0 1 2).and
    ((domainAt 0 1).and
      ((Formula.member 0 5).and (injectionAt 0 2 1).exists_).exists_).exists_

@[simp]
theorem realize_smallPartialFunctionFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E smallPartialFunctionFormula env ↔
      IsSmallPartialFunction E (env 0) (env 1) (env 2) (env 3) := by
  simp only [smallPartialFunctionFormula, realize_and, realize_partialFunctionAt,
    realize_exists, realize_domainAt, Realize, realize_injectionAt,
    IsSmallPartialFunction]
  rfl

/-- Slots `[a,b]`: ordinary inclusion according to the same membership. -/
def subsetFormula : Formula 2 :=
  .all ((Formula.member 0 1).implies (Formula.member 0 2))

@[simp]
theorem realize_subsetFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E subsetFormula env ↔ Subset E (env 0) (env 1) := by
  rfl

end Boffa.InternalFunctionFormulas
