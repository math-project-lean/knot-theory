import Pro002Resume.OriginalEndGivenChartReads

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndSmoothChartFields
open Pro002Resume.OriginalEndGivenChartReads
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open private spatialChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002Resume.OriginalEndProductChartPacket

/-- The exact same original spatial chart and positive-time coordinate. -/
def boundaryProductChart {K : Representative} (side : Bool) (z₀ : Circle)
    (tm : ↥Completion.PositiveTime) :
    OpenPartialHomeomorph (ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) EC :=
  (spatialChart (ASDGeometry.endKnot (K := K) side) z₀).prod
    (Completion.positiveTimeOpen.openPartialHomeomorphSubtypeCoe ⟨tm⟩)

/-- The original parent chart data, before adding any field smoothness or
Levi-Civita calculation. Field proofs are opaque projections of this packet. -/
structure ActualProductChartPacket {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (z₀ : Circle)
    (tm : ↥Completion.PositiveTime) where
  chart : OpenPartialHomeomorph (ASDGeometry.Complement G) EC
  chart_smooth :
    letI := G.ambientCharts
    ContMDiffOn (𝓡 4) 𝓘(ℝ,EC) ∞ chart chart.source
  inverse_smooth :
    letI := G.ambientCharts
    ContMDiffOn 𝓘(ℝ,EC) (𝓡 4) ∞ chart.symm chart.target
  slice : ∀ b : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side),
    actualEndSlice G side tm b ∈ chart.source ∧
      chart (actualEndSlice G side tm b) =
        (SphereIntegration.complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ b,tm.val)
  domain : ∀ r ∈ chart.target,
    1 < ((boundaryProductChart (K := K) side z₀ tm).symm r).2.val ∧
      ASDGeometry.openEndMap (K := K) (d := disk) side
        ((boundaryProductChart (K := K) side z₀ tm).symm r) ∉
          Set.range (Completion.surfaceMap disk)
  inverse_read : ∀ r (hr : r ∈ chart.target),
    chart.symm r = ASDGeometry.endPoint G side
      ((boundaryProductChart (K := K) side z₀ tm).symm r) (domain r hr).2
  inverse_derivative :
    letI := G.ambientCharts
    ∀ r (hr : r ∈ chart.target) (v : EC),
      mfderiv 𝓘(ℝ,EC) (𝓡 4) chart.symm r v =
        ASDGeometry.endVector G side
          ((boundaryProductChart (K := K) side z₀ tm).symm r) (domain r hr).2
          (mfderiv 𝓘(ℝ,SphereIntegration.R3) (𝓡 3)
            (spatialChart (ASDGeometry.endKnot (K := K) side) z₀).symm r.1 v.1,v.2)

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (side : Bool) (z₀ : Circle)
  (tm : ↥Completion.PositiveTime)

/-- The packet's actual inverse derivative is the same field read. -/
theorem packet_native_field_read
    (C : ActualProductChartPacket G side z₀ tm)
    (r : EC) (hr : r ∈ C.chart.target) (v : EC) :
  letI := G.ambientCharts
  chartNativeField C.chart v (C.chart.symm r) =
    ASDGeometry.endVector G side
      ((boundaryProductChart (K := K) side z₀ tm).symm r) (C.domain r hr).2
      (mfderiv 𝓘(ℝ,SphereIntegration.R3) (𝓡 3)
        (spatialChart (ASDGeometry.endKnot (K := K) side) z₀).symm r.1 v.1,v.2) := by
  letI := G.ambientCharts
  exact (chartNativeField_at_inverse C.chart r hr v).trans (C.inverse_derivative r hr v)

/-- The literal original time is read from the same packet. -/
theorem packet_native_time_read
    (C : ActualProductChartPacket G side z₀ tm)
    (r : EC) (hr : r ∈ C.chart.target) :
  letI := G.ambientCharts
  chartNativeField C.chart (0,1) (C.chart.symm r) =
    ASDGeometry.endVector G side
      ((boundaryProductChart (K := K) side z₀ tm).symm r) (C.domain r hr).2 (0,1) := by
  letI := G.ambientCharts
  exact given_original_end_chart_derivative_has_its_literal_time_read G side
    ((boundaryProductChart (K := K) side z₀ tm).symm r) (C.domain r hr).2
    C.chart r hr
    (mfderiv 𝓘(ℝ,SphereIntegration.R3) (𝓡 3)
      (spatialChart (ASDGeometry.endKnot (K := K) side) z₀).symm r.1)
    (C.inverse_derivative r hr)

/-- Smooth native coordinate fields are an opaque consequence of the
packet's forward/inverse smoothness, independent of a Raw assembly. -/
theorem packet_native_fields_smooth
    (C : ActualProductChartPacket G side z₀ tm) (v : EC) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : IsManifold (𝓡 4) ∞ (ASDGeometry.Complement G) := ASDGeometry.complementManifold G
  ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
    (fun p => (⟨p,chartNativeField C.chart v p⟩ :
      TangentBundle (𝓡 4) (ASDGeometry.Complement G))) C.chart.source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : IsManifold (𝓡 4) ∞ (ASDGeometry.Complement G) := ASDGeometry.complementManifold G
  exact chartNativeField_smooth C.chart C.chart_smooth C.inverse_smooth v

end Pro002Resume.OriginalEndProductChartPacket
