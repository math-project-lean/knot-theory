import KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauHasItsActualCompactValueCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover

noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
open KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauHasItsActualCompactValueCoordinates
  (the_same_original_end_axis_plateau_has_its_actual_compact_value_coordinates)
open KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
  (the_original_end_axis_cover_has_its_actual_flat_arclength_geometry)
open private physicalDerivative physical_read_sq from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreKeepsItsActualAxisArclengthJets
open private rankOne_frame_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore

namespace KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreHasBoundedPhysicalValues

private theorem continuous_physical_values (K : Representative) (n : ℕ)
    (hn : (n : ℝ) ≠ 0) (a : Core K n hn) :
    Continuous (valueRead K n a.val) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  exact (rankOne_frame_smooth K n hn a.val a.property.1 i).continuous

-- The compact set contains the axis. Only the comparison with the physical frame
-- needs a punctured point, which is supplied by the covering property.
private theorem bounded_on_axis_region (K : Representative) (n : ℕ)
    (hnpos : 0 < n) (hn : (n : ℝ) ≠ 0) (a : Core K n hn)
    (c : Circle) (r : ℝ) (hr : 0 < r) (hin : r ≤ innerRadius K)
    (ho : IsOpen (axisCoordinateRegion K (r / 2) c))
    (hc : IsCompact (closure (axisCoordinateRegion K (r / 2) c)))
    (hs : closure (axisCoordinateRegion K (r / 2) c) ⊆ tubeArclengthSpatialRegion K c r)
    (hcover : ∀ q : Complement K, q ∈ axisRegion K (r / 2) c ↔
      ∃ w ∈ axisCoordinateRegion K (r / 2) c,
        ((tubeArclengthSpatialChart K c).symm w).2 ≠ 0 ∧
        tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm w)) = (q : S3)) :
    ∃ B : ℝ, ∀ q ∈ axisRegion K (r / 2) c, ‖valueRead K n a.val q‖ ≤ B := by
  let A := tubeArclengthSpatialChart K c
  let Φ := fun w : ValueRow => tubeMap K (tubeSourceCover n (A.symm w))
  let U := tubeArclengthSpatialRegion K c r ∩ {w : ValueRow | (A.symm w).2 ≠ 0}
  obtain ⟨_, _, v, _, _, _, hv, _⟩ :=
    the_same_original_end_axis_plateau_has_its_actual_compact_value_coordinates
      K n hnpos hn c r hr hin ho hc hs
  obtain ⟨hsm, _, heval, _⟩ := hv a
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hsm.continuous.continuousOn
  obtain ⟨_, _, havoid, _, hgeom, _⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry K n hnpos hn c r hr hin
  refine ⟨B, ?_⟩
  intro q hq
  obtain ⟨w, hw, hz, he⟩ := (hcover q).mp hq
  have hu : w ∈ U := ⟨hs (subset_closure hw), hz⟩
  have hp : Φ w ∉ range K := havoid w hu
  let p : Complement K := ⟨Φ w, hp⟩
  have hpq : p = q := Subtype.ext he
  let J := physicalDerivative K n c w hp
  have hcoords : v a w = WithLp.toLp 2 (fun i : Fin 3 =>
      a.val p (J (EuclideanSpace.basisFun (Fin 3) ℝ i))) := by
    apply PiLp.ext
    intro i
    exact heval w hw hz hp i
  have hequal : ‖v a w‖ = ‖valueRead K n a.val p‖ := by
    rw [hcoords]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (physical_read_sq K n hn a.val a.property.1 p J
        (hgeom w hu hp).1 (hgeom w hu hp).2).1
  rw [← hpq, ← hequal]
  exact hB w (subset_closure hw)

theorem end_graph_core_has_bounded_physical_values :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    ∀ a : Core K n hn, ∃ A : ℝ, 0 ≤ A ∧ ∀ q, ‖valueRead K n a.val q‖ ≤ A := by
  classical
  intro K n hnpos hn a
  let r := innerRadius K
  have hr : 0 < r := innerRadius_pos K
  obtain ⟨A, _, _, harcs, haxis, hout, _⟩ :=
    the_same_original_end_cone_has_its_actual_finite_regular_and_axis_cover
      K n hnpos hn r hr le_rfl
  obtain ⟨D, hD⟩ := hout.exists_bound_of_continuousOn
    (continuous_physical_values K n hn a).continuousOn
  have hlocal (c : A) :
      ∃ B : ℝ, ∀ q ∈ axisRegion K (r / 2) c.val, ‖valueRead K n a.val q‖ ≤ B := by
    obtain ⟨_, _, _, _, _, ho, hc, hs, hcover⟩ := haxis c.val c.property
    exact bounded_on_axis_region K n hnpos hn a c.val r hr le_rfl ho hc hs hcover
  choose B hB using hlocal
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  refine ⟨max 0 (max M D), le_max_left _ _, ?_⟩
  intro q
  apply le_max_of_le_right
  by_cases hq : q ∈ complementTubeBall K (r / 2)
  · have hmem : (tubeInverse K q).1 ∈ ⋃ c ∈ A, smallerArc c := by
      rw [harcs]
      exact mem_univ _
    obtain ⟨c, hc, hcq⟩ := mem_iUnion₂.mp hmem
    let i : A := ⟨c, hc⟩
    exact le_max_of_le_left ((hB i q ⟨hq, hcq⟩).trans (hM ⟨i, rfl⟩))
  · exact le_max_of_le_right (hD q hq)

private theorem checkedExpected :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    ∀ a : Core K n hn, ∃ A : ℝ, 0 ≤ A ∧ ∀ q, ‖valueRead K n a.val q‖ ≤ A := end_graph_core_has_bounded_physical_values

end KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreHasBoundedPhysicalValues
