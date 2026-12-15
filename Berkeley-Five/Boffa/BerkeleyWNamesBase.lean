import Boffa.BerkeleySymmetric
import Boffa.GroundNameMap
import Boffa.InternalNameOperations
import Boffa.InternalFiniteSequences

/-! The checked pairs in the stem names of §6. Every condition, coordinate,
index and value in these formulas is an object of the ground model. -/

namespace Berkeley.WNames

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalCheckNames InternalNameOperations InternalSetNames
  InternalOmega GroundPoset GroundNameMap ForcingSymmetry

noncomputable section
variable {M : Type} {E : M → M → Prop}

def Entry (E : M → M → Prop) (p i n y : M) : Prop :=
  ∃ a z t T v, IsOrderedPair E p a z ∧ IsOrderedPair E z t T ∧ Rel E t n v ∧ Rel E v i y

def entryFormula : Formula 4 :=
  ((orderedPairAt 5 4 3).and ((orderedPairAt 3 2 1).and
    ((relAt 2 7 0).and (relAt 0 6 8)))).exists_.exists_.exists_.exists_.exists_

def entryAt {k : ℕ} (p i n y : Fin k) : Formula k :=
  entryFormula.rename (fourVars p i n y)

theorem entry_iff {k : ℕ} (p i n y : Fin k) (e : Fin k → M) :
    Realize E (entryAt p i n y) e ↔ Entry E (e p) (e i) (e n) (e y) := by
  simp only [entryAt,realize_rename,entryFormula,realize_exists,realize_and,
    realize_orderedPairAt,realize_relAt,Entry]
  rfl

theorem entry_code (hz : ZFModel E) (a t T i n y : M) :
    Entry E (orderedPair hz a (orderedPair hz t T)) i n y ↔
      ∃ v, Rel E t n v ∧ Rel E v i y := by
  constructor
  · rintro ⟨b,z,u,U,v,h,k,hv,hy⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp ((isOrderedPair_iff hz _ _ _).mp h)
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp ((isOrderedPair_iff hz _ _ _).mp k)
    exact ⟨v,hv,hy⟩
  · rintro ⟨v,hv,hy⟩
    exact ⟨_,_,_,_,v,(isOrderedPair_iff hz _ _ _).mpr rfl,
      (isOrderedPair_iff hz _ _ _).mpr rfl,hv,hy⟩

def Diff (E : M → M → Prop) (p i j : M) : Prop :=
  ∃ n y z, Entry E p i n y ∧ Entry E p j n z ∧ y ≠ z

def diffTest : Formula 3 :=
  ((entryAt 3 4 2 1).and ((entryAt 3 5 2 0).and (.neg (.equal 1 0)))).exists_.exists_.exists_

theorem diffTest_iff (p i j : M) :
    Realize E diffTest (extend p (params2 i j)) ↔ Diff E p i j := by
  simp only [diffTest,realize_exists,realize_and,entry_iff,realize_neg,Realize,Diff]
  rfl

structure Rows (S : Poset E) (hz : ZFModel E) (I κ : M) : Prop where
  typed : ∀ (p : Condition S) i n y, Entry E p.val i n y → E n (omega hz) ∧ E y κ
  unique : ∀ (p : Condition S) i n y z, Entry E p.val i n y → Entry E p.val i n z → y = z
  mono : ∀ p q : Condition S, q ≤ p → ∀ i n y, Entry E p.val i n y → Entry E q.val i n y
  total : ∀ i n, E i (product hz I (omega hz)) → E n (omega hz) →
    ∀ p : Condition S, ∃ q : Condition S, q ≤ p ∧ ∃ y, Entry E q.val i n y
  separate : ∀ i j, E i (product hz I (omega hz)) → E j (product hz I (omega hz)) → i ≠ j →
    ∀ p : Condition S, ∃ q : Condition S, q ≤ p ∧ Diff E q.val i j

variable (d : Symmetric.System E) {I κ : M}

def UnionEntry (i n y : M) : Prop := ∃ p ∈ d.G, Entry E p.val i n y

theorem generic_total (h : Rows d.S d.zf I κ) {i n}
    (hi : E i (product d.zf I (omega d.zf))) (hn : E n (omega d.zf)) :
    ∃ y, UnionEntry d i n y := by
  obtain ⟨p,hp,y,hy⟩ := d.gen.meets_definable d.zf (.exists_ (entryAt 1 2 3 0))
    (params2 i n) (fun p => ∃ y, Entry E p.val i n y)
    (by intro p; simp only [realize_exists,entry_iff]; rfl) (h.total i n hi hn)
  exact ⟨y,p,hp,hy⟩

theorem generic_unique (h : Rows d.S d.zf I κ) {i n y z}
    (hy : UnionEntry d i n y) (hz : UnionEntry d i n z) : y = z := by
  obtain ⟨p,hp,hyp⟩ := hy
  obtain ⟨q,hq,hzq⟩ := hz
  obtain ⟨r,_,hrp,hrq⟩ := d.gen.filter.directed _ hp _ hq
  exact h.unique r i n y z (h.mono p r hrp i n y hyp) (h.mono q r hrq i n z hzq)

theorem generic_diff (h : Rows d.S d.zf I κ) {i j}
    (hi : E i (product d.zf I (omega d.zf))) (hj : E j (product d.zf I (omega d.zf)))
    (hne : i ≠ j) : ∃ n y z, UnionEntry d i n y ∧ UnionEntry d j n z ∧ y ≠ z := by
  obtain ⟨p,hp,n,y,z,hy,hz,hne⟩ := d.gen.meets_definable d.zf diffTest
    (params2 i j) (fun p => Diff E p.val i j)
    (fun p => (diffTest_iff p.val i j).symm) (h.separate i j hi hj hne)
  exact ⟨n,y,z,⟨p,hp,hy⟩,⟨p,hp,hz⟩,hne⟩

def checked (x : M) : d.A := ⟨_,d.checks x⟩

def checkedMap (B : M) : DefinableNames d.code (fun x : Domain E B => checked d x.val) where
  arity := 1
  graph := checkAt 0 1 2
  params := extend d.top.val Fin.elim0
  graph_iff _ _ := (realize_checkAt _ _ _ _ _).trans (isCheck_iff_eq d.zf _ _ _)

def checksOf (B : M) := Classical.choose (exists_name_image d.zf (checkedMap d B))

theorem checksOf_spec (B c : M) : E c (checksOf d B) ↔
    ∃ x : Domain E B, d.code (checked d x.val) = c :=
  Classical.choose_spec (exists_name_image d.zf (checkedMap d B)) c

theorem checksOf_names (B c : M) (hc : E c (checksOf d B)) : IsName E d.S.carrier c := by
  obtain ⟨x,rfl⟩ := (checksOf_spec d B c).mp hc
  exact (checked d x.val).val.property

/-- The checked ordered pair (n,y) belongs to the row at coordinate i whenever
the n-th vector in the displayed stem has value y there. -/
def Listed (E : M → M → Prop) (B t i c p : M) : Prop :=
  ∃ z n y, E z B ∧ IsCheck E t z c ∧ IsOrderedPair E z n y ∧ Entry E p i n y

def listedFormula : Formula 5 :=
  ((Formula.member 2 6).and ((checkAt 2 3 7).and
    ((orderedPairAt 2 1 0).and (entryAt 4 5 1 0)))).exists_.exists_.exists_

theorem listed_iff (e : Fin 5 → M) : Realize E listedFormula e ↔
    Listed E (e 3) (e 4) (e 2) (e 0) (e 1) := by
  simp only [listedFormula,realize_exists,realize_and,Realize,realize_checkAt,
    realize_orderedPairAt,entry_iff,Listed]
  rfl

def rowEnv (κ i : M) := extend i (params2 (product d.zf (omega d.zf) κ) d.top.val)

def row (κ i : M) : d.All :=
  ⟨graph d.zf listedFormula (rowEnv d κ i)
      (checksOf d (product d.zf (omega d.zf) κ)) d.S.carrier,
    name_of_relation_to_names d.zf (checksOf_names d _) (graph_relation d.zf _ _ _ _)⟩

theorem row_rel (κ i c p : M) : Rel E (row d κ i).val c p ↔
    E p d.S.carrier ∧ Listed E (product d.zf (omega d.zf) κ) d.top.val i c p := by
  change Rel E (graph d.zf listedFormula (rowEnv d κ i)
      (checksOf d (product d.zf (omega d.zf) κ)) d.S.carrier) c p ↔ _
  rw [rel_graph,listed_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  obtain ⟨_,z,n,y,hz,hc,_⟩ := h
  exact (checksOf_spec d _ _).mpr ⟨⟨z,hz⟩,((isCheck_iff_eq d.zf _ _ _).mp hc).symm⟩

theorem row_child (κ i : M) (c : d.All) (p : Condition d.S) :
    Rel E (row d κ i).val c.val p.val ↔
      ∃ n y, E n (omega d.zf) ∧ E y κ ∧
        c = (checked d (orderedPair d.zf n y)).val ∧ Entry E p.val i n y := by
  rw [row_rel]
  constructor
  · rintro ⟨_,z,n,y,hz,hc,h,he⟩
    obtain rfl := (isOrderedPair_iff d.zf _ _ _).mp h
    obtain ⟨a,ha,b,hb,h⟩ := (mem_product d.zf _ _ _).mp hz
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf _ _ _ _).mp h
    exact ⟨_,_,ha,hb,Subtype.ext ((isCheck_iff_eq d.zf _ _ _).mp hc),he⟩
  · rintro ⟨n,y,hn,hy,rfl,he⟩
    exact ⟨p.property,_,n,y,(mem_product d.zf _ _ _).mpr ⟨n,hn,y,hy,rfl⟩,
      isCheck_check d.zf _ _,(isOrderedPair_iff d.zf _ _ _).mpr rfl,he⟩

theorem row_action {F : Symmetry d.full} (hF : F ∈ d.group) (κ i j : M)
    (he : ∀ (p : Condition d.S) n y, Entry E p.val i n y ↔ Entry E (F.condition p).val j n y) :
    F.names (row d κ i) = row d κ j := by
  apply d.names_ext
  intro c p
  obtain ⟨c,rfl⟩ := F.names.surjective c
  obtain ⟨p,rfl⟩ := F.condition.surjective p
  rw [d.action _ hF,row_child,row_child]
  have hc (n y : M) : F.names c = (checked d (orderedPair d.zf n y)).val ↔
      c = (checked d (orderedPair d.zf n y)).val := by
    exact (iff_of_eq (congrArg (F.names c = ·) (d.fixes_check F hF _).symm)).trans F.names.injective.eq_iff
  simp only [hc,he]

end
end Berkeley.WNames
