import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PositivePath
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
open Geometry.GG13CoverLift Geometry.GG13CoverNative
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z∈actualStrictTail S p) (haxis : normalProjection z=0)
  (δ : ℝ) (hδ : 0<δ) (hδr : δ≤actualFlatMetricRadius S hS hAb p z hz)
  (v : E2) (hv : ‖v‖≤axisNormalRadius δ) (hv0 : v≠0)

include haxis hδ hδr hv hv0 in
theorem actualPositiveNativeLift_offAxis (t : ℝ) :
    actualPositiveNativeLift nu (z+normalInclusion v) t∈
      OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart := by
  rw [actualOffAxisSource_eq]
  have hb := actualPositiveNativeLift_stays_in_box nu z haxis hδ v hv t
  have hr := fixedNativeBox_mono z hδr hb
  have hs := (GG14Data.ofActual S hS p z hz.1).native_source
    (actualFlatMetricBox_in_metric S hS hAb p z hz hr)
  refine ⟨hs,?_⟩
  change normalProjection (actualPositiveNativeLift nu (z+normalInclusion v) t)≠0
  rw [actualPositiveNativeLift_axis_slice nu z haxis,map_add,haxis,
    original_normalProjection_inclusion,zero_add]
  have hn := KnotHolonomy.ContractRevision20261109.SourceNativePositiveMeridianLift.nativePositiveLiftValue_norm nu v t
  intro he
  rw [he,norm_zero] at hn
  exact hv0 (norm_eq_zero.mp hn.symm)

/-- The actual lift now takes values in the ORIGINAL off-axis source, with
membership produced for every real parameter, not just assumed. -/
def actualPositiveCoverLift (t : ℝ) :
    OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart :=
  ⟨actualPositiveNativeLift nu (z+normalInclusion v) t,
    actualPositiveNativeLift_offAxis S hS hAb p z hz haxis δ hδ hδr v hv hv0 t⟩

/-- The SAME positive meridian is a genuine original complement-valued curve. -/
def actualPositivePhysicalCurve (t : ℝ) : ASDGeometry.Complement S.completion :=
  coverPoint nu (S.atlas.charts p).chart
    (actualPositiveCoverLift S hS hAb p z hz haxis δ hδ hδr v hv hv0 t)

theorem actualPositivePhysicalCurve_contMDiff :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞
      (actualPositivePhysicalCurve S hS hAb p z hz haxis δ hδ hδr v hv hv0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q0 := actualPositivePhysicalCurve S hS hAb p z hz haxis δ hδ hδr v hv hv0 0
  intro t
  have hγ := (actualPositiveNativeLift_contDiff nu (z+normalInclusion v)).contMDiff t
  have hc := (coverBaseExtension_smoothAt S p q0
    (actualPositiveCoverLift S hS hAb p z hz haxis δ hδ hδr v hv hv0 t)).comp t hγ
  apply hc.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun s =>
    (coverBaseExtension_apply S p q0
      (actualPositiveCoverLift S hS hAb p z hz haxis δ hδ hδr v hv hv0 s)).symm)

theorem actualPositivePhysicalCurve_closed :
    actualPositivePhysicalCurve S hS hAb p z hz haxis δ hδ hδr v hv hv0 1 =
      actualPositivePhysicalCurve S hS hAb p z hz haxis δ hδ hδr v hv hv0 0 := by
  apply Subtype.ext
  change uniformizingMap S.completion nu (S.atlas.charts p).chart
      (actualPositiveNativeLift nu (z+normalInclusion v) 1)=
    uniformizingMap S.completion nu (S.atlas.charts p).chart
      (actualPositiveNativeLift nu (z+normalInclusion v) 0)
  rw [actualPositiveNativeLift_terminal,actualPositiveNativeLift_initial]
  apply (S.atlas.charts p).deck_base 1
  have h := (actualPositiveNativeLift_offAxis S hS hAb p z hz haxis δ hδ hδr v hv hv0 0).1
  simpa only [actualPositiveNativeLift_initial] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositivePhysicalCurve
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositivePhysicalCurve_contMDiff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositivePhysicalCurve_closed
