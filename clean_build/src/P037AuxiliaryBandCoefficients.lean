import P037AuxiliaryBandFieldEquiv

/-! Literal exact-band scalar, source-one-form, and genuine SD2 fields.
The coefficient fibre remains the original initial fibre; the same actual
base reflection acts in every tangent slot. The dependent field inverse is
restricted to the actual partial diffeomorphism's source and target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFields
open P037BandCoordinates P037BandMaps P037BandPoints P037Matching P037Hodge
open P037OutgoingCalibration P037ProductCalibration P037OriginalFlat
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) [NeZero n]
local notation "F" => InitialFibre x d S hS hAb anchor

theorem outgoingFieldEquiv_coefficients (ia : OutgoingChartIndex x d n hn × ℝ)
    (s : OutgoingCylinderFields x d n hn S hS hAb anchor B ia)
    (z : (outgoingTransition x d n hn S anchor B ia).source) :
    coefficients (outgoingFieldEquiv x d n hn S hS hAb anchor B ia s z) =
      literalPullback (coefficients (s ((outgoingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z))) := rfl

theorem incomingFieldEquiv_coefficients (ia : IncomingChartIndex × ℝ)
    (s : IncomingCylinderFields x d n hn S hS hAb anchor B ia)
    (z : (incomingTransition x d n hn S anchor B ia).source) :
    coefficients (incomingFieldEquiv x d n hn S hS hAb anchor B ia s z) =
      literalPullback (coefficients (s ((incomingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z))) := rfl


#print axioms outgoingFieldEquiv_coefficients
#print axioms incomingFieldEquiv_coefficients
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFields
