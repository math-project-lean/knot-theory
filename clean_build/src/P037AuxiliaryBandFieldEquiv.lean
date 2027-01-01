import P037BandFieldBase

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

abbrev OutgoingCapPacket (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4) :=
  Packet (V:=F) ((P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z)
    (tailSign x d n hn ia z)

abbrev OutgoingCylinderPacket (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4) :=
  Packet (V:=F) ((P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor ia z)
    (outgoingCylinderSign x d n hn ia z)

/-- Pointwise metric-Hodge transport for the literal outgoing band copy. -/
def outgoingPointCopy (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingTransition x d n hn S anchor B ia).source) :
    OutgoingCylinderPacket x d n hn S hS hAb anchor B (ia.1,-ia.2)
      (outgoingTransition x d n hn S anchor B ia z) ≃
    OutgoingCapPacket x d n hn S hS hAb anchor B ia z := by
  exact calibratedScalarOneSD nativeBasis
    ((P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z)
    ((P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (ia.1,-ia.2)
      (outgoingTransition x d n hn S anchor B ia z))
    tangentReflection (LinearIsometryEquiv.refl ℝ F)
    (tailSign x d n hn ia z)
    (outgoingCylinderSign x d n hn (ia.1,-ia.2) (outgoingTransition x d n hn S anchor B ia z))
    (tailSign_square x d n hn ia z) (outgoingCylinder_square x d n hn _ _)
    (by
      rw [outgoingTransition_value x d n hn S anchor B ia z hz]
      exact outgoingTransition_calibrated x d n hn ia z)
    (by
      intro v w
      rw [outgoingTransition_value x d n hn S anchor B ia z hz]
      exact outgoingTransition_metric x d n hn S anchor B hS ia z hz v w)

abbrev IncomingCapPacket (ia : IncomingChartIndex × ℝ) (z : E4) :=
  Packet (V:=F) ((P037IncomingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z)
    (-incomingCylinderSign ia z)

abbrev IncomingCylinderPacket (ia : IncomingChartIndex × ℝ) (z : E4) :=
  Packet (V:=F) ((P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z)
    (incomingCylinderSign ia z)

/-- Pointwise metric-Hodge transport for the literal incoming band copy. -/
def incomingPointCopy (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (incomingTransition x d n hn S anchor B ia).source) :
    IncomingCylinderPacket x d n hn S hS hAb anchor (ia.1,-ia.2)
      (incomingTransition x d n hn S anchor B ia z) ≃
    IncomingCapPacket x d n hn S hS hAb anchor B ia z := by
  exact calibratedScalarOneSD nativeBasis
    ((P037IncomingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z)
    ((P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (ia.1,-ia.2)
      (incomingTransition x d n hn S anchor B ia z))
    tangentReflection (LinearIsometryEquiv.refl ℝ F)
    (-incomingCylinderSign ia z)
    (incomingCylinderSign (ia.1,-ia.2) (incomingTransition x d n hn S anchor B ia z))
    (by simpa only [neg_sq] using incomingCylinder_square ia z) (incomingCylinder_square _ _)
    (by
      rw [incomingTransition_value x d n hn S anchor B ia z hz]
      exact incomingTransition_calibrated ia z)
    (by
      intro v w
      rw [incomingTransition_value x d n hn S anchor B ia z hz]
      exact incomingTransition_metric x d n hn S anchor B hS ia z hz v w)

abbrev OutgoingCylinderFields (ia : OutgoingChartIndex x d n hn × ℝ) :=
  ∀ z : (outgoingTransition x d n hn S anchor B ia).target,
    OutgoingCylinderPacket x d n hn S hS hAb anchor B (ia.1,-ia.2) z.val
abbrev OutgoingCapFields (ia : OutgoingChartIndex x d n hn × ℝ) :=
  ∀ z : (outgoingTransition x d n hn S anchor B ia).source,
    OutgoingCapPacket x d n hn S hS hAb anchor B ia z.val

/-- Genuine inverse between fields on the two stated outgoing band domains. -/
def outgoingFieldEquiv (ia : OutgoingChartIndex x d n hn × ℝ) :
    OutgoingCylinderFields x d n hn S hS hAb anchor B ia ≃
    OutgoingCapFields x d n hn S hS hAb anchor B ia :=
  (Equiv.piCongrLeft (fun z : (outgoingTransition x d n hn S anchor B ia).target =>
    OutgoingCylinderPacket x d n hn S hS hAb anchor B (ia.1,-ia.2) z.val)
    (outgoingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv).symm.trans
    (Equiv.piCongrRight (fun z => outgoingPointCopy x d n hn S hS hAb anchor B ia z.val z.property))

abbrev IncomingCylinderFields (ia : IncomingChartIndex × ℝ) :=
  ∀ z : (incomingTransition x d n hn S anchor B ia).target,
    IncomingCylinderPacket x d n hn S hS hAb anchor (ia.1,-ia.2) z.val
abbrev IncomingCapFields (ia : IncomingChartIndex × ℝ) :=
  ∀ z : (incomingTransition x d n hn S anchor B ia).source,
    IncomingCapPacket x d n hn S hS hAb anchor B ia z.val

/-- Genuine inverse between fields on the two stated incoming band domains. -/
def incomingFieldEquiv (ia : IncomingChartIndex × ℝ) :
    IncomingCylinderFields x d n hn S hS hAb anchor B ia ≃
    IncomingCapFields x d n hn S hS hAb anchor B ia :=
  (Equiv.piCongrLeft (fun z : (incomingTransition x d n hn S anchor B ia).target =>
    IncomingCylinderPacket x d n hn S hS hAb anchor (ia.1,-ia.2) z.val)
    (incomingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv).symm.trans
    (Equiv.piCongrRight (fun z => incomingPointCopy x d n hn S hS hAb anchor B ia z.val z.property))


#print axioms outgoingPointCopy
#print axioms incomingPointCopy
#print axioms outgoingFieldEquiv
#print axioms incomingFieldEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFields
