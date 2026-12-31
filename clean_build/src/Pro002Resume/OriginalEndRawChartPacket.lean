import Pro002Resume.OriginalEndProductChartPacket
import Pro002Resume.OriginalEndGeometryRegions

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndProductChartPacket
open Pro002Resume.OriginalEndGeometryRegions
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open private published_end_chart_in_the_same_named_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002Resume.OriginalEndRawChartPacket
universe u

/-- Raw geometry returns the parent's original chart packet directly.
No native-field smoothness or derivative normalization is rebuilt here. -/
theorem original_Raw_supplies_its_actual_product_chart_packet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime) (ht : 1 < tm.val)
    (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) :
    Nonempty (ActualProductChartPacket S.completion side z₀ tm) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let B := KnotHolonomy.Family.KnotComplement.Complement
    (ASDGeometry.endKnot (K := K) side)
  obtain ⟨region,hOpen,hMembership⟩ :=
    original_Raw_geometry_has_its_same_open_end_regions S hGeom
  let hp : ∀ b : B, ASDGeometry.openEndMap (K := K) (d := disk) side (b.val,tm) ∉
      Set.range (Completion.surfaceMap disk) :=
    fun b => actual_boundary_cylinder_is_off_surface S.completion side (b,tm)
  have hc := published_end_chart_in_the_same_named_coordinates S.completion side (region side)
    (hOpen side) (hMembership side) z₀ tm ht hp y
  let endChart := Classical.choose hc
  have hd := Classical.choose_spec hc
  let hDom := Classical.choose hd.2.2.2.2.2
  have hInverse := Classical.choose_spec hd.2.2.2.2.2
  let C : ActualProductChartPacket S.completion side z₀ tm :=
    { chart := endChart.trans (boundaryProductChart (K := K) side z₀ tm)
      chart_smooth := hd.2.2.1
      inverse_smooth := hd.2.2.2.1
      slice := hd.2.2.2.2.1
      domain := hDom
      inverse_read := hInverse.1
      inverse_derivative := hInverse.2 }
  exact ⟨C⟩

end Pro002Resume.OriginalEndRawChartPacket
