import KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCover

/-! Direct readback through the old atlas chart into the literal original ambient measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Set Function MeasureTheory Manifold
open scoped ENNReal Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCover

namespace KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCoverActual
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace

theorem originalNativeUniformizer_normalizedMeasure_actual
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) :
    Measure.map (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts p).chart)
      (originalNormalNormalizedCoverMeasure S p) =
      (originalFullMeasure S).restrict (S.metricData.normalCharts p).chart.target := by
  have hchart := hS.atlasReduction.1 p
  rw [hchart]
  let U := ASDGeometry.normalUniformizingCoordinates nu
  let C := (S.metricData.normalCharts p).chart
  let μ := originalNormalNormalizedCoverMeasure S p
  change Measure.map (C ∘ U) μ = _
  have hmap : Measure.map U μ = originalNormalCoordinateMeasure S p :=
    originalNormalNormalizedCoverMeasure_map S hS p
  have hU : AEMeasurable U μ := (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable.aemeasurable
  have hC : AEMeasurable C (Measure.map U μ) := by
    rw [hmap]
    exact originalNormalChart_aemeasurable S p
  rw [← hC.map_map_of_aemeasurable hU, hmap]
  exact originalNormalCoordinateMeasure_readback S p

#check originalNativeUniformizer_normalizedMeasure_actual
#print axioms originalNativeUniformizer_normalizedMeasure_actual

end KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCoverActual
