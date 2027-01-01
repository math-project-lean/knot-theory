import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalCurve
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16 Geometry.GG17ParallelCurve
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z∈actualStrictTail S p) (haxis : normalProjection z=0)
  (δ : ℝ) (hδ : 0<δ) (hδr : δ≤actualFlatMetricRadius S hS hAb p z hz)
  (v : E2) (hv : ‖v‖≤axisNormalRadius δ)

include haxis hδ hδr hv in
theorem actualPositiveLift_in_frame_domain (t : ℝ) :
    actualPositiveNativeLift nu (z+normalInclusion v) t ∈
      fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz) :=
  fixedNativeBox_mono z hδr (actualPositiveNativeLift_stays_in_box nu z haxis hδ v hv t)

/-- Actual unique native parallel transport along the constructed positive
lift; its initial value is supplied through the original metric inverse. -/
def actualPositiveTransport (a : AdjointModel) (t : ℝ) : AdjointModel :=
  actualCurveTransport S hS hAb p z hz (actualPositiveNativeLift nu (z+normalInclusion v)) 0
    (actualPositiveLift_in_frame_domain S hS hAb p z hz haxis δ hδ hδr v hv 0) a t

theorem actualPositiveTransport_initial (a : AdjointModel) :
    actualPositiveTransport S hS hAb p z hz haxis δ hδ hδr v hv a 0=a :=
  actualCurveTransport_initial S hS hAb p z hz _ _ _ a

theorem actualPositiveTransport_hasDerivAt (a : AdjointModel) (t : ℝ) :
    HasDerivAt (actualPositiveTransport S hS hAb p z hz haxis δ hδ hδr v hv a)
      (-(actualReferenceCoverCoefficients S hS p
        (actualPositiveNativeLift nu (z+normalInclusion v) t)
        (deriv (actualPositiveNativeLift nu (z+normalInclusion v)) t)
        (actualPositiveTransport S hS hAb p z hz haxis δ hδ hδr v hv a t))) t := by
  have hγ := ((actualPositiveNativeLift_contDiff nu (z+normalInclusion v)).differentiable (by simp)) t
  exact actualCurveTransport_hasDerivAt S hS hAb p z hz _ 0 _ a t _ hγ.hasDerivAt
    (actualPositiveLift_in_frame_domain S hS hAb p z hz haxis δ hδ hδr v hv t)

theorem actualPositiveTransport_norm (a : AdjointModel) (t : ℝ) :
    ‖actualPositiveTransport S hS hAb p z hz haxis δ hδ hδr v hv a t‖=‖a‖ :=
  actualCurveTransport_norm S hS hAb p z hz _ 0 _ a t
    (actualPositiveLift_in_frame_domain S hS hAb p z hz haxis δ hδ hδr v hv t)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositiveTransport_initial
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositiveTransport_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositiveTransport_norm
