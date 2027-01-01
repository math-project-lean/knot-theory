import P053E29AuxiliaryGeometry

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 1
open Set Function MeasureTheory Filter Manifold
open scoped ContDiff Topology BigOperators Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open Geometry.GG41IncomingMeasure Geometry.GG41IncomingPhysicalMeasure
open Geometry.GG41OutgoingPhysicalMeasure
open Geometry.GG41CollarMeasure
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeEuclideanL2
open P038.LocalizedCompletion P053.RellichNativeFinite


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor)

variable (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "B" => adjoint x d S hS hAb anchor hn G part
local notation "g" => metric x d S hS anchor hn G part

/- The actual prescribed orientation on each unchanged raw native chart.
The outgoing cap minus and outgoing signed-tail minus are each retained once;
the two cylinders use their original positive raw clocks. -/
def originalOrientationSign : (A).Chart → (A).Model → ℝ := by
  cases part with
  | outgoingCap => exact P037OutgoingCalibration.coordinateSign x d n hn
  | incomingCap =>
      letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
      exact P037GlobalCalibration.coordinateSign (𝓡 4)
        (P037IncomingCalibration.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le)
        (P037IncomingGeometry.radialDiffeomorph x d G.gamma G.gamma_pos G.gamma_lt_width.le)
  | outgoingCylinder => exact P037ProductCalibration.outgoingCylinderSign x d n hn
  | incomingCylinder => exact P037ProductCalibration.incomingCylinderSign

/- Literal inverse-Gram physical Hodge, with every alternating tangent slot.
NativeHodgeTwoData by itself only records a smooth involution; the receiving
port below additionally identifies it with this fixed actual operator. -/
def originalStarField (i : (A).Chart) (z : (A).Model)
    (a : NativeAlternating (A).dimension 2 (V i)) : NativeAlternating (A).dimension 2 (V i) := by
  cases part with
  | outgoingCap =>
      exact P037Hodge.calibratedHodge (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        ((metric x d S hS anchor hn G .outgoingCap).tensor i z)
        (originalOrientationSign x d S hS anchor hn G .outgoingCap i z) a
  | incomingCap =>
      exact P037Hodge.calibratedHodge (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        ((metric x d S hS anchor hn G .incomingCap).tensor i z)
        (originalOrientationSign x d S hS anchor hn G .incomingCap i z) a
  | outgoingCylinder =>
      exact P037Hodge.calibratedHodge (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        ((metric x d S hS anchor hn G .outgoingCylinder).tensor i z)
        (originalOrientationSign x d S hS anchor hn G .outgoingCylinder i z) a
  | incomingCylinder =>
      exact P037Hodge.calibratedHodge (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        ((metric x d S hS anchor hn G .incomingCylinder).tensor i z)
        (originalOrientationSign x d S hS anchor hn G .incomingCylinder i z) a



#print axioms originalOrientationSign
#print axioms originalStarField
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
