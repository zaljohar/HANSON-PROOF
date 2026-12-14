import Boffa.InternalTermAssembly
import Boffa.InternalHierarchyInduction

/-!
# Actual finite terms for every member of the concrete hierarchy

Every valid existing term program can be extended to represent a seed
member or a defining-operation output whose parameter values are already
represented. The finite-parameter assembly theorem supplies an actual
reference graph and one common extended program. Fixed-formula internal
hierarchy induction then gives actual finite programs for every hierarchy
member, with seed leaves from TC({A}).

The theorem does not yet replace these seed leaves by the manuscript's
old data and generic rows, or prove that the resulting support is finite.
-/

namespace Boffa.InternalTermClosure

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalOrdinals InternalOmega InternalFiniteSequences
  InternalFormulaCodes InternalTransitiveClosure InternalConstructibleClass
  InternalTermEvaluation InternalTermValues InternalTermRepresentability
  InternalTermAssembly InternalTermExtensions

universe u
variable {M : Type u} {E : M → M → Prop}

theorem represented_seed (hZF : ZFModel E) (A : M) {B x : M} (hx : E x B) :
    Represented E A B x := by
  intro p n hp
  refine ⟨update hZF p n (InternalTermInstructions.leaf hZF x), succ hZF n, n,
    InternalTermInstructions.append_leaf hZF hp hx, ?_,
    append_leaf_nodeValue hZF A hp hx⟩
  intro z hz
  exact (mem_update hZF z p n (InternalTermInstructions.leaf hZF x)).mpr (Or.inl hz)

/-- Actual finite assembly discharges the closure obligation; no assembly
or representation callback is left except representation of the inputs. -/
theorem represented_value (hZF : ZFModel E) {A B α e s V z : M}
    (hα : IsOrdinal E α) (he : IsCode E e) (hs : IsFiniteSequence E s V)
    (hparams : ∀ i x : M, Rel E s i x → Represented E A B x)
    (hz : InternalDefinableOperation.Value E A α e s z) :
    Represented E A B z := by
  intro p n hp
  obtain ⟨m, hm, hs⟩ := hs
  obtain ⟨q, d, r, hq, hpq, hr, hvalues⟩ :=
    exists_assembly hZF hp hm (InternalUnboundedFunctions.functionOn_of_function hs) hparams
  obtain ⟨f, hf, _⟩ := exists_unique_evaluation hZF A hq
  have hread : Values E f r s := values_of_functions hZF hr hf.2.2.1 hs (by
    intro i j x hij hix
    exact (nodeValue_iff_rel hZF hf j x).mp (hvalues i j x hij hix))
  have hrfin : IsFiniteSequence E r d := ⟨m, hm, hr⟩
  refine ⟨update hZF q d (InternalTermInstructions.apply hZF α e r), succ hZF d, d,
    InternalTermInstructions.append_apply hZF hq hα he hrfin, ?_,
    append_apply_nodeValue hZF hf hα he hrfin hread hz⟩
  intro w hw
  exact (mem_update hZF w q d (InternalTermInstructions.apply hZF α e r)).mpr
    (Or.inl (hpq w hw))

/-- A seed carrier covering the actual initial stage suffices. The
induction uses the fixed representability formula, including all prefixes. -/
theorem represented_of_inHierarchy (hZF : ZFModel E) (A B : M)
    (hseed : Subset E (transitiveClosure hZF (singleton hZF A)) B)
    {x : M} (hx : InHierarchy E A x) : Represented E A B x := by
  have h := InternalHierarchyInduction.of_inHierarchy hZF representedPredicate
    (extend A (extend B Fin.elim0)) A (by
      intro z hz
      exact (realize_representedPredicate E _).mpr (represented_seed hZF A (hseed z hz)))
    (by
      intro α V e s z hV he hs hparams hz
      apply (realize_representedPredicate E _).mpr
      exact represented_value hZF (InternalSatisfactionHierarchy.isOrdinal_of_isLevel hV)
        he hs (fun i y hiy => (realize_representedPredicate E _).mp (hparams i y hiy)) hz)
    hx
  exact (realize_representedPredicate E _).mp h

theorem hasTerm_of_inHierarchy (hZF : ZFModel E) (A B : M)
    (hseed : Subset E (transitiveClosure hZF (singleton hZF A)) B)
    {x : M} (hx : InHierarchy E A x) : HasTerm E A B x :=
  represented_hasTerm hZF (represented_of_inHierarchy hZF A B hseed hx)

/-- Every actual node output is in the hierarchy if its permitted seed
values are. The concrete F operation already has all outputs in the class. -/
theorem inHierarchy_of_nodeValue (hZF : ZFModel E) {A B p n i x : M}
    (hseed : ∀ b : M, E b B → InHierarchy E A b)
    (hx : NodeValue E A B p n i x) : InHierarchy E A x := by
  obtain ⟨f, hf, hix⟩ := hx
  have hi := InternalUnboundedFunctions.functionOn_typed hZF hf.2.2.1 hix
  obtain ⟨inst, _, hstep⟩ := (InternalProgramEvaluation.evaluation_iff hZF
    operationFormula (parameters A B) p n f).mp hf.2 |>.2.2 i x hi hix
  rcases (operation_iff A B inst _ x).mp hstep with
    ⟨b, _, hb, rfl⟩ | ⟨α, e, r, s, _, _, hz⟩
  · exact hseed _ hb
  · exact InternalConstructibleClass.value_relation_mem hZF hz

theorem inHierarchy_of_hasTerm (hZF : ZFModel E) {A B x : M}
    (hseed : ∀ b : M, E b B → InHierarchy E A b)
    (hx : HasTerm E A B x) : InHierarchy E A x := by
  obtain ⟨p, n, i, hi⟩ := hx
  exact inHierarchy_of_nodeValue hZF hseed hi

/-- Exact representation using the actual zero stage as the seed carrier.
All programs, evaluation graphs and internal finite lengths are actual
model objects; no external list replaces them. -/
theorem inHierarchy_iff_hasTerm (hZF : ZFModel E) (A x : M) :
    InHierarchy E A x ↔
      HasTerm E A (transitiveClosure hZF (singleton hZF A)) x := by
  constructor
  · exact hasTerm_of_inHierarchy hZF A _ (fun _ h => h)
  · exact inHierarchy_of_hasTerm hZF
      (fun b hb => mem_of_level (InternalSatisfactionHierarchy.isLevel_zero hZF A) hb)

theorem inHierarchy_iff_represented (hZF : ZFModel E) (A x : M) :
    InHierarchy E A x ↔
      Represented E A (transitiveClosure hZF (singleton hZF A)) x := by
  constructor
  · exact represented_of_inHierarchy hZF A _ (fun _ h => h)
  · intro hx
    exact (inHierarchy_iff_hasTerm hZF A x).mpr (represented_hasTerm hZF hx)

/-- Expanded endpoint exposing the actual program and its unique evaluator. -/
theorem exists_program_of_inHierarchy (hZF : ZFModel E) {A x : M}
    (hx : InHierarchy E A x) :
    ∃ p n i f : M,
      IsEvaluation E A (transitiveClosure hZF (singleton hZF A)) p n f ∧
      Rel E f i x := by
  obtain ⟨p, n, i, f, hf, hix⟩ := (inHierarchy_iff_hasTerm hZF A x).mp hx
  exact ⟨p, n, i, f, hf, hix⟩

end Boffa.InternalTermClosure
