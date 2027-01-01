import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalCurve
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16
open KnotHolonomy.ContractRevision20261109.SourceNativePositiveMeridianLift
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z∈actualStrictTail S p) (haxis : normalProjection z=0)
  (δ : ℝ) (hδ : 0<δ) (hδr : δ≤actualFlatMetricRadius S hS hAb p z hz)
  (v : E2) (hv : ‖v‖≤axisNormalRadius δ) (hv0 : v≠0)

/-- Exact pointwise readback through the ORIGINAL adapted chart, not merely
an orientation class, winding number or conjugacy of meridians. -/
theorem actualPositivePhysicalCurve_original_readback (t : unitInterval) :
    (actualPositivePhysicalCurve S hS hAb p z hz haxis δ hδ hδr v hv hv0 t.val).val =
      (S.atlas.charts p).chart.chart
        (z+normalInclusion (nativePositiveNormalLoop
          (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu v) t)) := by
  change (S.atlas.charts p).chart.chart (normalUniformizingCoordinates nu
      (actualPositiveNativeLift nu (z+normalInclusion v) t.val))=_
  rw [actualPositiveNativeLift_uniformizing_coordinates nu (S.atlas.charts p).positive_order z haxis]

/- Source membership is supplied for that exact original positive curve,
so the preceding readback never evaluates the original chart outside source. -/
include hS hAb hz haxis hδ hδr hv hv0 in
theorem actualPositivePhysicalCurve_original_source (t : unitInterval) :
    z+normalInclusion (nativePositiveNormalLoop
        (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu v) t) ∈
      (S.atlas.charts p).chart.chart.source := by
  have h := (actualPositiveNativeLift_offAxis S hS hAb p z hz haxis δ hδ hδr v hv hv0 t.val).1
  change normalUniformizingCoordinates nu
    (actualPositiveNativeLift nu (z+normalInclusion v) t.val) ∈ (S.atlas.charts p).chart.chart.source at h
  rw [actualPositiveNativeLift_uniformizing_coordinates nu (S.atlas.charts p).positive_order z haxis] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositivePhysicalCurve_original_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositivePhysicalCurve_original_source
