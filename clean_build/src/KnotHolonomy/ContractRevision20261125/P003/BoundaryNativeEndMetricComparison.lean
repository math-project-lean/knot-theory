import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndChart

/-!
Exact comparison of the original four-dimensional cone metric and the
original boundary product metric, on their actual common physical points.
The end differential is inverted only after its genuine invertibility is
proved from the original completion immersion and equal dimensions.
This is input for the remaining geometric cover-lift theorem, not a claim
that arbitrary smooth axis-preserving transitions lift smoothly.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndMetricComparison
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open BoundaryNativeEndChart

universe u
variable {K : Representative} {d : ImmersedDisk K}

def openEndDerivativeEquiv (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    letI := G.ambientCharts
    TangentSpace Completion.ambientEndModel p ≃L[ℝ]
      TangentSpace (𝓡 4) (ASDGeometry.openEndMap (d := d) side p) := by
  letI := G.ambientCharts
  have hi : Injective (mfderiv Completion.ambientEndModel (𝓡 4)
      (ASDGeometry.openEndMap (d := d) side) p) := by
    cases side with
    | false => exact G.innerOpenEnd_immersion.mfderiv_injective (by simp) p
    | true => exact G.outerOpenEnd_immersion.mfderiv_injective (by simp) p
  apply (LinearMap.linearEquivOfInjective
    (mfderiv Completion.ambientEndModel (𝓡 4)
      (ASDGeometry.openEndMap (d := d) side) p).toLinearMap hi ?_).toContinuousLinearEquiv
  change Module.finrank ℝ (Model 3 × ℝ) = Module.finrank ℝ (Model 4)
  simp

/-- The literal normal-chart tangent, read in the same original product end. -/
def chartToEndTangent (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (z u : Model 4) :
    TangentSpace Completion.ambientEndModel p := by
  letI := G.ambientCharts
  exact (openEndDerivativeEquiv G side p).symm
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u))

theorem chartPoint_eq_endPoint (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (hbase : C.chart z = ASDGeometry.openEndMap (d := d) side p) :
    ASDGeometry.normalChartPoint G C z hz hn = ASDGeometry.endPoint G side p hp :=
  Subtype.ext hbase

theorem chartVector_eq_endVector (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (hbase : C.chart z = ASDGeometry.openEndMap (d := d) side p) (u : Model 4) :
    ASDGeometry.normalChartVector G C z hz hn u =
      ASDGeometry.endVector G side p hp (chartToEndTangent G C side p z u) := by
  let ambientCharts := G.ambientCharts
  unfold ASDGeometry.normalChartVector ASDGeometry.endVector
  rw [chartPoint_eq_endPoint G C side p hp z hz hn hbase]
  change ASDGeometry.inclusionDerivativeInverse G (ASDGeometry.endPoint G side p hp) _ =
    ASDGeometry.inclusionDerivativeInverse G (ASDGeometry.endPoint G side p hp)
      ((openEndDerivativeEquiv G side p)
        ((openEndDerivativeEquiv G side p).symm _))
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Both sides are the SAME original physical tensor. No comparison metric
or regularity premise is introduced. -/
theorem coneEndMetricComparison {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (z : Model 4) (hz : z ∈ (S.metricData.normalCharts a).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (hbase : (S.metricData.normalCharts a).chart z =
      ASDGeometry.openEndMap (d := d) side p) (u v : Model 4) :
    ASDGeometry.coneTensor n (S.metricData.surfaceMetrics a)
      (S.metricData.normalConnections a) z u v =
    (chartToEndTangent S.completion (S.metricData.normalCharts a) side p z u).2 *
      (chartToEndTangent S.completion (S.metricData.normalCharts a) side p z v).2 +
    patchedConeInner (ASDGeometry.endKnot (K := K) side) (n : ℝ)
      (ASDGeometry.endBoundaryPoint S.completion side p hp)
      (ASDGeometry.endSpatialVector S.completion side p hp
        (chartToEndTangent S.completion (S.metricData.normalCharts a) side p z u))
      (ASDGeometry.endSpatialVector S.completion side p hp
        (chartToEndTangent S.completion (S.metricData.normalCharts a) side p z v)) := by
  have hc := hS.metric.2.1.2.2 a z hz hn u v
  rw [chartVector_eq_endVector S.completion _ side p hp z hz hn hbase u,
    chartVector_eq_endVector S.completion _ side p hp z hz hn hbase v,
    chartPoint_eq_endPoint S.completion _ side p hp z hz hn hbase] at hc
  exact hc.symm.trans (hS.metric.2.2 side p ht hp _ _)

#print axioms openEndDerivativeEquiv
#print axioms chartVector_eq_endVector
#print axioms coneEndMetricComparison

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndMetricComparison
