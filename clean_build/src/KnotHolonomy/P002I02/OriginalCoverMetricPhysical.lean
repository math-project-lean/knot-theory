import KnotHolonomy.P002I02.OriginalCoverCoefficients
import KnotHolonomy.P002I02.OriginalUniformizerTangent

/-! Physical metric readback of the original covering tangent. The only
normal-chart equality used below is the original hS.atlasReduction output.
No new isometry assumption is introduced. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}

theorem originalUniformizedCoordinates_offAxis
    (C : ASDAdjoint.OrbifoldChart E nu omega)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart) :
    ¬ ((ASDGeometry.normalUniformizingCoordinates nu z.val) 2 = 0 ∧
      (ASDGeometry.normalUniformizingCoordinates nu z.val) 3 = 0) := by
  intro hzero
  exact z.property.2 ((C.chart.surface_iff _ z.property.1).mpr hzero)

/-- The original covering tangent is exactly the original normal-chart
tangent evaluated on the derivative of the original coordinate cover. -/
theorem originalCoverTangent_eq_normalChartVector
    (C : ASDAdjoint.OrbifoldChart E nu omega)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart) (v : Model 4) :
    ASDAdjoint.coverTangent nu C.chart z v =
      ASDGeometry.normalChartVector G C.chart (ASDGeometry.normalUniformizingCoordinates nu z.val)
        z.property.1 (originalUniformizedCoordinates_offAxis E C z)
        (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val v) := by
  let := G.ambientCharts
  let := G.ambientManifold
  have hC := (C.chart.smooth.contMDiffAt
    (C.chart.chart.open_source.mem_nhds z.property.1)).mdifferentiableAt (by simp)
  have hN := (ASDGeometry.normalUniformizingCoordinates_contDiffAt nu
    (originalOffAxis_normalProjection_ne_zero E C z)).contMDiffAt.mdifferentiableAt (by simp)
  have hd := mfderiv_comp z.val hC hN
  rw [mfderiv_eq_fderiv] at hd
  have hv := congrArg (fun L =>
    ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint nu C.chart z)
      (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v))) hd
  exact hv

variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The original metric on actual physical covering tangents equals its
literal prescribed cone tensor. The supplied original metric condition and
the supplied original atlas-reduction equality are both consumed. -/
theorem originalMetric_coverTangent_eq_cone
    (hS : S.GeometryConditions)
    (p : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (u v : Model 4) :
    S.metricData.metric.tensor (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z)
      (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z u)
      (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v) =
    ASDGeometry.coneTensor nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
      (ASDGeometry.normalUniformizingCoordinates nu z.val)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val u)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val v) := by
  rw [originalCoverTangent_eq_normalChartVector S.bundle (S.atlas.charts p) z u,
    originalCoverTangent_eq_normalChartVector S.bundle (S.atlas.charts p) z v]
  have hcone := hS.metric.2.1.2.2 p
  have hchart := hS.atlasReduction.1 p
  rw [← hchart] at hcone
  exact hcone (ASDGeometry.normalUniformizingCoordinates nu z.val) z.property.1
    (originalUniformizedCoordinates_offAxis S.bundle (S.atlas.charts p) z) _ _

#print axioms originalUniformizedCoordinates_offAxis
#print axioms originalCoverTangent_eq_normalChartVector
#print axioms originalMetric_coverTangent_eq_cone

end KnotHolonomy.P002I02
