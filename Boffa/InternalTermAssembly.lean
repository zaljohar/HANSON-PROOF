import Boffa.InternalTermRepresentability
import Boffa.InternalTermExtensions

/-!
# Assembly of actual internally finite parameter representations

Every value of an actual finite input graph is assumed represented after
every existing valid program prefix. A single fixed-formula omega induction
then extends the prefix to one program representing all input values, with
an actual reference graph selecting the corresponding nodes. Old node
meanings survive each extension by the proved prefix theorem.

No external finite list, internal Choice, term concatenation, or renumbering
of already compiled instructions is used. Representability of the inputs
remains an explicit premise; the hierarchy theorem supplies it by induction.
-/

namespace Boffa.InternalTermAssembly

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalUnboundedFunctions
  InternalOrdinals InternalOmega InternalTermInstructions InternalTermEvaluation
  InternalTermRepresentability InternalTermExtensions

universe u
variable {M : Type u} {E : M → M → Prop}

/-- One actual extended program and a reference graph for the first k inputs. -/
def Assembled (E : M → M → Prop) (A B p s k : M) : Prop :=
  ∃ q d r : M, IsProgram E B q d ∧ Subset E p q ∧ IsFunction E r k d ∧
    ∀ i j x : M, Rel E r i j → Rel E s i x → NodeValue E A B q d j x

/-- Slots `[A,B,p,s,k]`; all witness programs, lengths and references are objects. -/
def assembledFormula : Formula 5 :=
  ((programAt 4 2 1).and
    ((subsetFormula.rename (binaryVars 5 2)).and
      ((functionFormula.rename (ternaryVars 0 7 1)).and
        (.all (.all (.all ((relAt 3 2 1).implies
          ((relAt 9 2 0).implies (nodeValueAt 6 7 5 4 1 0))))))))).exists_.exists_.exists_

@[simp] theorem realize_assembledFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E assembledFormula env ↔
      Assembled E (env 0) (env 1) (env 2) (env 3) (env 4) := by
  simp only [assembledFormula, realize_exists, realize_and, realize_programAt,
    realize_rename, realize_subsetFormula, realize_functionFormula,
    Realize, realize_relAt, realize_nodeValueAt, Assembled]
  rfl

def assembledAt {n : ℕ} (A B p s k : Fin n) : Formula n :=
  assembledFormula.rename (InternalDefinabilityHierarchy.fiveVars A B p s k)

@[simp] theorem realize_assembledAt (E : M → M → Prop) {n : ℕ}
    (A B p s k : Fin n) (env : Fin n → M) :
    Realize E (assembledAt A B p s k) env ↔
      Assembled E (env A) (env B) (env p) (env s) (env k) := by
  simp only [assembledAt, realize_rename, realize_assembledFormula]
  rfl

/-- The fixed induction predicate has slots `[k,A,B,p,s,m]`. -/
def boundedAssemblyFormula : Formula 6 :=
  (subsetFormula.rename (binaryVars 0 5)).implies (assembledAt 1 2 3 4 0)

@[simp] theorem realize_boundedAssemblyFormula (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E boundedAssemblyFormula env ↔
      (Subset E (env 0) (env 5) →
        Assembled E (env 1) (env 2) (env 3) (env 4) (env 0)) := by
  simp only [boundedAssemblyFormula, Realize, realize_rename,
    realize_subsetFormula, realize_assembledAt]
  rfl

theorem assembled_zero (hZF : ZFModel E) {A B p s n : M}
    (hp : IsProgram E B p n) : Assembled E A B p s (empty hZF) := by
  refine ⟨p, n, empty hZF, hp, (fun _ hx => hx), isFunction_empty hZF n, ?_⟩
  intro i j _ hij _
  exact False.elim (not_rel_empty hZF i j hij)

/-- Add one represented input while retaining every earlier reference value. -/
theorem assembled_successor (hZF : ZFModel E) {A B p s k m : M}
    (hs : IsFunctionOn E s m) (hkm : E k m)
    (hk : Assembled E A B p s k)
    (hrep : ∀ i x : M, Rel E s i x → Represented E A B x) :
    Assembled E A B p s (succ hZF k) := by
  obtain ⟨q, d, r, hq, hpq, hr, hvalues⟩ := hk
  obtain ⟨x, hkx⟩ := hs.2.2 k hkm
  obtain ⟨q', d', j, hq', hqq', hjx⟩ := hrep k x hkx q d hq
  have hdd' := program_domain_subset hZF hq hq' hqq'
  have hr' : IsFunction E r k d' :=
    ⟨partialFunction_mono hr.1 (fun _ hx => hx) hdd', hr.2⟩
  have hjd' := nodeValue_typed hZF hjx
  refine ⟨q', d', update hZF r k j, hq',
    (fun z hz => hqq' z (hpq z hz)), function_update_on_succ hZF hr' hjd', ?_⟩
  intro i j' x' hij' hix'
  rcases (rel_update hZF r k j i j').mp hij' with hold | ⟨rfl, rfl⟩
  · exact nodeValue_mono hZF hq hq' hqq' (hvalues i j' x' hold hix')
  · exact hs.2.1 i x x' hkx hix' ▸ hjx

/-- Assemble any internally finite family of represented values into one
actual extended program and one actual graph of backward-node references. -/
theorem exists_assembly (hZF : ZFModel E) {A B p n s m : M}
    (hp : IsProgram E B p n) (hm : IsNatural E m) (hs : IsFunctionOn E s m)
    (hrep : ∀ i x : M, Rel E s i x → Represented E A B x) :
    Assembled E A B p s m := by
  let params : Fin 5 → M := extend A (extend B (extend p (extend s (extend m Fin.elim0))))
  have hind := omega_induction hZF boundedAssemblyFormula params ?_ ?_
  · exact (realize_boundedAssemblyFormula E (extend m params)).mp
      (hind m ((mem_omega hZF m).mpr hm)) (fun _ hx => hx)
  · apply (realize_boundedAssemblyFormula E (extend (empty hZF) params)).mpr
    intro _
    exact assembled_zero hZF hp
  · intro k _ ih
    apply (realize_boundedAssemblyFormula E (extend (succ hZF k) params)).mpr
    intro hsub
    have hkm : Subset E k m := fun i hi =>
      hsub i ((mem_succ hZF i k).mpr (Or.inl hi))
    have hk := (realize_boundedAssemblyFormula E (extend k params)).mp ih hkm
    have hkinm : E k m := hsub k ((mem_succ hZF k k).mpr (Or.inr rfl))
    exact assembled_successor hZF hs hkinm hk hrep

end Boffa.InternalTermAssembly
