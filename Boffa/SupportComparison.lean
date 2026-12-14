import Boffa.CountableGeneric
import Boffa.GenericTransport
import Boffa.TupleRecords

/-!
# Comparing locally determined pullbacks in two actual filter families

The comparison family is constructed to meet both a given countable dense
family and its transported requirements. It and its inverse transport then
meet the original requirements and both contain the determining condition.

Concrete displacement and filter construction therefore turn local
determination, copy transport, and equality of the two evaluated values into
stabilizer invariance. Local determination is explicitly a premise here: the
forcing truth/preservation theorem needed to obtain it for every internal
`L(A)` subset has not been proved by defining this comparison interface.
-/

namespace Boffa.SupportComparison

universe u v w z s c
variable {Coord V K Xi : Type u} {Index : Type v} {Input : Type w}
variable {Object : Type z} {Value : Type s} {κ : Cardinal.{u}}

open CountableGeneric

/-- Meeting every member of the specified dense family. -/
def Meets (D : Index → SmallBits κ Coord → Prop)
    (G : Set (SmallBits κ Coord)) : Prop := ∀ i, ∃ q ∈ G, D i q

/-- Transport preserves all three filter properties, not only directedness. -/
theorem filter_transport (π : Equiv.Perm Coord) (G : Set (SmallBits κ Coord))
    (hG : IsFilterFamily G) : IsFilterFamily (GenericCopy.transport π G) := by
  obtain ⟨p, hp⟩ := hG.1
  refine ⟨⟨SmallBits.permute π p, p, hp, rfl⟩,
    GenericCopy.directed_transport π G hG.2.1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ b hab
  have hweak : Extends a.bits (SmallBits.permute π.symm b).bits := by
    apply (SmallBits.extends_permute_iff π (SmallBits.permute π.symm b) a).mp
    simpa using hab
  exact ⟨SmallBits.permute π.symm b, hG.2.2 a ha _ hweak, SmallBits.permute_symm' π b⟩

/-- Pulling a dense predicate back along the condition equivalence remains
dense. This proves density of the second half of the doubled requirements. -/
theorem dense_transport (π : Equiv.Perm Coord)
    (D : SmallBits κ Coord → Prop) (hD : SmallBits.Dense D) :
    SmallBits.Dense (fun q => D (SmallBits.permute π.symm q)) := by
  intro p
  obtain ⟨r, hrp, hrD⟩ := hD (SmallBits.permute π.symm p)
  refine ⟨SmallBits.permute π r, ?_, ?_⟩
  · simpa using (SmallBits.extends_permute_iff π (SmallBits.permute π.symm p) r).mpr hrp
  · simpa using hrD

/-- From a common extension of `p` and its image, construct one comparison
filter whose inverse transport is also a filter meeting all original dense
requirements. Both filters contain `p`. -/
theorem exists_comparison_filters [Countable Index]
    (π : Equiv.Perm Coord) (p r : SmallBits κ Coord)
    (hrp : Extends r.bits p.bits)
    (hrimage : Extends r.bits (SmallBits.permute π p).bits)
    (D : Index → SmallBits κ Coord → Prop) (hdense : ∀ i, SmallBits.Dense (D i)) :
    ∃ G : Set (SmallBits κ Coord),
      IsFilterFamily G ∧ Meets D G ∧ p ∈ G ∧
      IsFilterFamily (GenericCopy.transport π.symm G) ∧
      Meets D (GenericCopy.transport π.symm G) ∧
      p ∈ GenericCopy.transport π.symm G := by
  let E : Sum Index Index → SmallBits κ Coord → Prop
    | .inl i => D i
    | .inr i => fun q => D i (SmallBits.permute π.symm q)
  have hE : ∀ i, SmallBits.Dense (E i) := by
    intro i
    cases i with
    | inl i => exact hdense i
    | inr i => exact dense_transport π (D i) (hdense i)
  obtain ⟨G, hG, hrG, hmeet⟩ := CountableGeneric.exists_filter_meeting r E hE
  have hmeetG : Meets D G := fun i => hmeet (.inl i)
  have hmeetT : Meets D (GenericCopy.transport π.symm G) := by
    intro i
    obtain ⟨q, hq, hDq⟩ := hmeet (.inr i)
    exact ⟨SmallBits.permute π.symm q, ⟨q, hq, rfl⟩, hDq⟩
  have hpG : p ∈ G := hG.2.2 r hrG p hrp
  have himageG : SmallBits.permute π p ∈ G := hG.2.2 r hrG _ hrimage
  exact ⟨G, hG, hmeetG, hpG, filter_transport π.symm G hG, hmeetT,
    SmallBits.permute π p, himageG, SmallBits.permute_symm π p⟩

/-- The comparison argument itself. The determining assertion is required
only for filters meeting the given dense family and containing `p`.

`copy_transport` identifies the copied input across the two families;
`value_transport` identifies the evaluator output. Neither premise asserts
anything about membership of the ground subset `Y`. Its invariance is the
conclusion derived using the actual common comparison filter. -/
theorem pullback_invariant_of_local_determination [Countable Index]
    (π : Equiv.Perm Coord) (p r : SmallBits κ Coord)
    (hrp : Extends r.bits p.bits)
    (hrimage : Extends r.bits (SmallBits.permute π p).bits)
    (D : Index → SmallBits κ Coord → Prop) (hdense : ∀ i, SmallBits.Dense (D i))
    (rename : Input → Input)
    (copy : Set (SmallBits κ Coord) → Input → Object)
    (value : Set (SmallBits κ Coord) → Value)
    (belongs : Object → Value → Prop) (Y : Set Input)
    (copy_transport : ∀ G, IsFilterFamily G → ∀ x,
      copy (GenericCopy.transport π.symm G) x = copy G (rename x))
    (value_transport : ∀ G, IsFilterFamily G →
      value (GenericCopy.transport π.symm G) = value G)
    (determines : ∀ G, IsFilterFamily G → Meets D G → p ∈ G → ∀ x,
      belongs (copy G x) (value G) ↔ x ∈ Y) :
    ∀ x, x ∈ Y ↔ rename x ∈ Y := by
  obtain ⟨G, hG, hmeetG, hpG, hT, hmeetT, hpT⟩ :=
    exists_comparison_filters π p r hrp hrimage D hdense
  intro x
  have hleft := determines (GenericCopy.transport π.symm G) hT hmeetT hpT x
  rw [copy_transport G hG x, value_transport G hG] at hleft
  exact hleft.symm.trans (determines G hG hmeetG hpG (rename x))

/-- Fiber displacement supplies the common extension required by the
comparison theorem. Only the cardinal/protected-set bounds are supplied. -/
theorem pullback_invariant_of_fiber_local_determination [Countable Index]
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hcarrier : κ ≤ Cardinal.mk K)
    (p : SmallBits κ ((V × K) × Xi)) (B : Set (V × K))
    (g : Equiv.Perm V) (hg : ∀ c ∈ B, g c.1 = c.1) (hB : Cardinal.mk B < κ)
    (D : Index → SmallBits κ ((V × K) × Xi) → Prop)
    (hdense : ∀ i, SmallBits.Dense (D i))
    (rename : Input → Input)
    (copy : Set (SmallBits κ ((V × K) × Xi)) → Input → Object)
    (value : Set (SmallBits κ ((V × K) × Xi)) → Value)
    (belongs : Object → Value → Prop) (Y : Set Input)
    (copy_transport : ∀ σ G, IsFilterFamily G → ∀ x,
      copy (GenericCopy.transport (FiberPermutations.bitPerm g σ).symm G) x =
        copy G (rename x))
    (value_transport : ∀ σ,
      (∀ c : (V × K) × Xi, c.1 ∈ B → FiberPermutations.bitPerm g σ c = c) →
      ∀ G, IsFilterFamily G →
      value (GenericCopy.transport (FiberPermutations.bitPerm g σ).symm G) = value G)
    (determines : ∀ G, IsFilterFamily G → Meets D G → p ∈ G → ∀ x,
      belongs (copy G x) (value G) ↔ x ∈ Y) :
    ∀ x, x ∈ Y ↔ rename x ∈ Y := by
  obtain ⟨σ, r, hfix, hrp, hrimage⟩ :=
    FiberPermutations.exists_compatible_bitPerm κ hκ hcarrier p B g hg hB
  exact pullback_invariant_of_local_determination
    (FiberPermutations.bitPerm g σ) p r hrp hrimage D hdense rename copy value belongs Y
    (copy_transport σ) (value_transport σ hfix) determines

/-- Project a finite set of row parameters to a finite vertex support.
The support conclusion is derived; the unproved forcing-truth boundary is
the explicit `determines` hypothesis, not an assumed support property. -/
theorem list_supported_of_local_determination {Color : Type c} [Countable Index]
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hcarrier : κ ≤ Cardinal.mk K)
    (p : SmallBits κ ((V × K) × Xi)) (B : Finset (V × K))
    (color : V → Color) (adj : V → V → Prop)
    (D : Index → SmallBits κ ((V × K) × Xi) → Prop)
    (hdense : ∀ i, SmallBits.Dense (D i))
    (copy : Set (SmallBits κ ((V × K) × Xi)) → List V → Object)
    (value : Set (SmallBits κ ((V × K) × Xi)) → Value)
    (belongs : Object → Value → Prop) (Y : Set (List V))
    (copy_transport : ∀ (g : ColoredGraph.Automorphism color adj) σ G,
      IsFilterFamily G → ∀ x,
      copy (GenericCopy.transport (FiberPermutations.bitPerm g.toEquiv σ).symm G) x =
        copy G (x.map g))
    (value_transport : ∀ (g : ColoredGraph.Automorphism color adj) σ,
      (∀ c : (V × K) × Xi, c.1 ∈ B →
        FiberPermutations.bitPerm g.toEquiv σ c = c) →
      ∀ G, IsFilterFamily G →
      value (GenericCopy.transport (FiberPermutations.bitPerm g.toEquiv σ).symm G) = value G)
    (determines : ∀ G, IsFilterFamily G → Meets D G → p ∈ G → ∀ x,
      belongs (copy G x) (value G) ↔ x ∈ Y) :
    TupleRecords.ListSupported color adj (B.toList.map Prod.fst) Y := by
  classical
  intro g hg
  have hfix : ∀ c ∈ (B : Set (V × K)), g.toEquiv c.1 = c.1 := by
    intro c hc
    exact hg c.1 (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩)
  have hsmall : Cardinal.mk (B : Set (V × K)) < κ :=
    (Cardinal.lt_aleph0_of_finite (B : Set (V × K))).trans_le hκ
  exact pullback_invariant_of_fiber_local_determination κ hκ hcarrier p B
    g.toEquiv hfix hsmall D hdense (List.map g) copy value belongs Y
    (copy_transport g) (value_transport g) determines

end Boffa.SupportComparison
