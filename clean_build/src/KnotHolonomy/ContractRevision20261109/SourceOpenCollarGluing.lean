import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Maps.OpenQuotient

/-!
The literal quotient for two open pieces glued by a supplied partial
homeomorphism. Each original piece embeds openly, and its charts lift to
an actual charted-space structure on the quotient.  The gluing relation
and its saturation are proved here; no quotient/chart conclusion is an
input field.

This construction does not assert that an arbitrary open gluing is
Hausdorff, smooth, or an orbifold.  In an excision application the actual
truncated collars, closed cross graph, smooth transitions, deck lifts,
and operator/domain compatibility must still be supplied from geometry.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology

namespace KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing

universe u v w
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  (e : OpenPartialHomeomorph M N)

def collarRel : M ⊕ N → M ⊕ N → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => x ∈ e.source ∧ e x = y
  | .inr x, .inl y => y ∈ e.source ∧ e y = x

theorem collarRel_equivalence : Equivalence (collarRel e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x <;> rfl
  · rintro (x | x) (y | y) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  · rintro (x | x) (y | y) (z | z) hxy hyz
    · exact hxy.trans hyz
    · change x = y at hxy
      subst y
      exact hyz
    · exact e.injOn hxy.1 hyz.1 (hxy.2.trans hyz.2.symm)
    · change y = z at hyz
      subst z
      exact hxy
    · change y = z at hyz
      subst z
      exact hxy
    · exact hxy.2.symm.trans hyz.2
    · change x = y at hxy
      subst y
      exact hyz
    · exact hxy.trans hyz

def collarSetoid : Setoid (M ⊕ N) := ⟨collarRel e, collarRel_equivalence e⟩

abbrev GluedCollar := Quotient (collarSetoid e)

def collarQuotient : M ⊕ N → GluedCollar e := Quotient.mk (collarSetoid e)

theorem collarQuotient_eq_iff (x y : M ⊕ N) :
    collarQuotient e x = collarQuotient e y ↔ collarRel e x y := Quotient.eq

theorem collarQuotient_surjective : Surjective (collarQuotient e) := Quotient.mk_surjective

theorem collarQuotient_isQuotientMap : IsQuotientMap (collarQuotient e) :=
  isQuotientMap_quotient_mk'

def leftInclusion (x : M) : GluedCollar e := collarQuotient e (.inl x)
def rightInclusion (x : N) : GluedCollar e := collarQuotient e (.inr x)

theorem leftInclusion_injective : Injective (leftInclusion e) := by
  intro x y h
  exact (collarQuotient_eq_iff e (.inl x) (.inl y)).mp h

theorem rightInclusion_injective : Injective (rightInclusion e) := by
  intro x y h
  exact (collarQuotient_eq_iff e (.inr x) (.inr y)).mp h

theorem left_right_eq_iff (x : M) (y : N) :
    leftInclusion e x = rightInclusion e y ↔ x ∈ e.source ∧ e x = y :=
  collarQuotient_eq_iff e (.inl x) (.inr y)

theorem saturation_left (U : Set (M ⊕ N)) :
    Sum.inl ⁻¹' (collarQuotient e ⁻¹' (collarQuotient e '' U)) =
      Sum.inl ⁻¹' U ∪ (e.source ∩ e ⁻¹' (Sum.inr ⁻¹' U)) := by
  ext x
  constructor
  · rintro ⟨z, hz, he⟩
    cases z with
    | inl y =>
      have h : y = x := (collarQuotient_eq_iff e (.inl y) (.inl x)).mp he
      subst y
      exact Or.inl hz
    | inr y =>
      have h := (collarQuotient_eq_iff e (.inr y) (.inl x)).mp he
      refine Or.inr ⟨h.1, ?_⟩
      change Sum.inr (e x) ∈ U
      rw [h.2]
      exact hz
  · rintro (hx | ⟨hx, hU⟩)
    · exact ⟨.inl x, hx, rfl⟩
    · exact ⟨.inr (e x), hU,
        (collarQuotient_eq_iff e (.inr (e x)) (.inl x)).mpr ⟨hx, rfl⟩⟩

theorem saturation_right (U : Set (M ⊕ N)) :
    Sum.inr ⁻¹' (collarQuotient e ⁻¹' (collarQuotient e '' U)) =
      Sum.inr ⁻¹' U ∪ (e.target ∩ e.symm ⁻¹' (Sum.inl ⁻¹' U)) := by
  ext y
  constructor
  · rintro ⟨z, hz, he⟩
    cases z with
    | inl x =>
      have h := (collarQuotient_eq_iff e (.inl x) (.inr y)).mp he
      have hy : y ∈ e.target := h.2 ▸ e.map_source h.1
      have hx : e.symm y = x := h.2 ▸ e.left_inv h.1
      refine Or.inr ⟨hy, ?_⟩
      change Sum.inl (e.symm y) ∈ U
      rw [hx]
      exact hz
    | inr x =>
      have h : x = y := (collarQuotient_eq_iff e (.inr x) (.inr y)).mp he
      subst x
      exact Or.inl hz
  · rintro (hy | ⟨hy, hU⟩)
    · exact ⟨.inr y, hy, rfl⟩
    · exact ⟨.inl (e.symm y), hU,
        (collarQuotient_eq_iff e (.inl (e.symm y)) (.inr y)).mpr
          ⟨e.map_target hy, e.right_inv hy⟩⟩

theorem saturation_isOpen (U : Set (M ⊕ N)) (hU : IsOpen U) :
    IsOpen (collarQuotient e ⁻¹' (collarQuotient e '' U)) := by
  apply isOpen_sum_iff.mpr
  rw [saturation_left, saturation_right]
  exact ⟨(hU.preimage continuous_inl).union
      (e.isOpen_inter_preimage (hU.preimage continuous_inr)),
    (hU.preimage continuous_inr).union
      (e.symm.isOpen_inter_preimage (hU.preimage continuous_inl))⟩

theorem collarQuotient_isOpenMap : IsOpenMap (collarQuotient e) := by
  intro U hU
  exact (collarQuotient_isQuotientMap e).isOpen_preimage.mp (saturation_isOpen e U hU)

theorem collarQuotient_isOpenQuotientMap : IsOpenQuotientMap (collarQuotient e) :=
  ⟨collarQuotient_surjective e, (collarQuotient_isQuotientMap e).continuous,
    collarQuotient_isOpenMap e⟩

theorem leftInclusion_isOpenEmbedding : IsOpenEmbedding (leftInclusion e) :=
  .of_continuous_injective_isOpenMap
    ((collarQuotient_isQuotientMap e).continuous.comp continuous_inl)
    (leftInclusion_injective e) ((collarQuotient_isOpenMap e).comp isOpenMap_inl)

theorem rightInclusion_isOpenEmbedding : IsOpenEmbedding (rightInclusion e) :=
  .of_continuous_injective_isOpenMap
    ((collarQuotient_isQuotientMap e).continuous.comp continuous_inr)
    (rightInclusion_injective e) ((collarQuotient_isOpenMap e).comp isOpenMap_inr)

instance gluedCollar_secondCountable [SecondCountableTopology M] [SecondCountableTopology N] :
    SecondCountableTopology (GluedCollar e) :=
  (collarQuotient_isOpenQuotientMap e).secondCountableTopology

def crossGraph : Set (M × N) := {p | p.1 ∈ e.source ∧ e p.1 = p.2}

def crossPair : M × N → (M ⊕ N) × (M ⊕ N) := Prod.map Sum.inl Sum.inr

theorem collarRel_decomposition :
    {p : (M ⊕ N) × (M ⊕ N) | collarRel e p.1 p.2} =
      diagonal (M ⊕ N) ∪ crossPair '' crossGraph e ∪
        Prod.swap '' (crossPair '' crossGraph e) := by
  apply Subset.antisymm
  · rintro ⟨x, y⟩ h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact Or.inl (Or.inl (congrArg Sum.inl h))
      | inr y => exact Or.inl (Or.inr ⟨(x, y), h, rfl⟩)
    | inr x =>
      cases y with
      | inl y => exact Or.inr ⟨(Sum.inl y, Sum.inr x), ⟨(y, x), h, rfl⟩, rfl⟩
      | inr y => exact Or.inl (Or.inl (congrArg Sum.inr h))
  · intro p h
    rcases h with (h | h) | h
    · have hp : p.1 = p.2 := h
      change collarRel e p.1 p.2
      rw [hp]
      exact (collarRel_equivalence e).refl p.2
    · rcases h with ⟨q, hq, rfl⟩
      exact hq
    · rcases h with ⟨q, ⟨z, hz, rfl⟩, rfl⟩
      exact hz

/-- The precise additional topological check required for actual cut
collars: their cross graph must be closed. An arbitrary open gluing is
not silently assumed Hausdorff. -/
theorem gluedCollar_t2Space_of_closedCrossGraph [T2Space M] [T2Space N]
    (hcross : IsClosed (crossGraph e)) : T2Space (GluedCollar e) := by
  apply (t2Space_iff_of_isOpenQuotientMap (collarQuotient_isOpenQuotientMap e)).mpr
  have hc : IsClosed (crossPair '' crossGraph e) :=
    (IsClosedEmbedding.inl.prodMap IsClosedEmbedding.inr).isClosedMap _ hcross
  have hrel : IsClosed {p : (M ⊕ N) × (M ⊕ N) | collarRel e p.1 p.2} := by
    rw [collarRel_decomposition]
    exact (isClosed_diagonal.union hc).union
      ((Homeomorph.prodComm (M ⊕ N) (M ⊕ N)).isClosedMap _ hc)
  simpa only [collarQuotient_eq_iff] using hrel

section Charts
variable {H : Type w} [TopologicalSpace H] [Nonempty H]
  [ChartedSpace H M] [ChartedSpace H N]

def pieceChart : M ⊕ N → OpenPartialHomeomorph (GluedCollar e) H
  | .inl x => (chartAt H x).lift_openEmbedding (leftInclusion_isOpenEmbedding e)
  | .inr x => (chartAt H x).lift_openEmbedding (rightInclusion_isOpenEmbedding e)

theorem pieceChart_source (x : M ⊕ N) :
    collarQuotient e x ∈ (pieceChart (H := H) e x).source := by
  cases x with
  | inl x => exact ⟨x, mem_chart_source H x, rfl⟩
  | inr x => exact ⟨x, mem_chart_source H x, rfl⟩

def collarRepresentative (q : GluedCollar e) : M ⊕ N :=
  Classical.choose (collarQuotient_surjective e q)

theorem collarRepresentative_spec (q : GluedCollar e) :
    collarQuotient e (collarRepresentative e q) = q :=
  Classical.choose_spec (collarQuotient_surjective e q)

instance gluedCollar_chartedSpace : ChartedSpace H (GluedCollar e) where
  atlas := range (pieceChart (H := H) e)
  chartAt q := pieceChart e (collarRepresentative e q)
  mem_chart_source q := by
    have h := pieceChart_source (H := H) e (collarRepresentative e q)
    rwa [collarRepresentative_spec] at h
  chart_mem_atlas q := ⟨collarRepresentative e q, rfl⟩

end Charts

#print axioms collarRel_equivalence
#print axioms collarQuotient_eq_iff
#print axioms collarQuotient_surjective
#print axioms collarQuotient_isQuotientMap
#print axioms leftInclusion_injective
#print axioms rightInclusion_injective
#print axioms left_right_eq_iff
#print axioms saturation_left
#print axioms saturation_right
#print axioms saturation_isOpen
#print axioms collarQuotient_isOpenMap
#print axioms collarQuotient_isOpenQuotientMap
#print axioms leftInclusion_isOpenEmbedding
#print axioms rightInclusion_isOpenEmbedding
#print axioms gluedCollar_secondCountable
#print axioms collarRel_decomposition
#print axioms gluedCollar_t2Space_of_closedCrossGraph
#print axioms pieceChart_source
#print axioms collarRepresentative_spec
#print axioms gluedCollar_chartedSpace

end KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
