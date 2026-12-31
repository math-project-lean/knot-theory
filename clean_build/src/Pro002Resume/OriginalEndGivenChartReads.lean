import Pro002Resume.OriginalEndSmoothChartFields
import Pro002Resume.OriginalEndSmoothMap

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndSmoothChartFields
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace Pro002Resume.OriginalEndGivenChartReads

/-- The field of a given chart at its inverse point is exactly its actual
inverse derivative. No Raw data or metric packet is normalized here. -/
theorem chartNativeField_at_inverse
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (A : OpenPartialHomeomorph P EC) (r : EC) (hr : r ∈ A.target) (v : EC) :
    chartNativeField A v (A.symm r) = mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm r v := by
  dsimp only [chartNativeField]
  rw [A.right_inv hr]

/-- A given original derivative read has the literal original time vector:
the spatial component is the image of zero under the given actual linear
spatial derivative. This is an opaque pointwise packet consumer. -/
theorem given_original_end_chart_derivative_has_its_literal_time_read
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk))
    (A : OpenPartialHomeomorph (ASDGeometry.Complement G) EC)
    (r : EC) (hr : r ∈ A.target)
    (L : SphereIntegration.R3 →L[ℝ] Model 3) :
  letI := G.ambientCharts
  (∀ v : EC, mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm r v =
      ASDGeometry.endVector G side p hp (L v.1,v.2)) →
    chartNativeField A (0,1) (A.symm r) = ASDGeometry.endVector G side p hp (0,1) := by
  letI := G.ambientCharts
  intro hRead
  apply (chartNativeField_at_inverse A r hr (0,1)).trans
  simpa only [Prod.fst,Prod.snd,map_zero] using hRead (0,1)

end Pro002Resume.OriginalEndGivenChartReads
