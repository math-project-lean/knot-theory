import P053E29AuxiliaryStar
import P053CalibratedHodgeData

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
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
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


theorem originalOrientationSign_square (i : (A).Chart) (z : (A).Model) :
    (originalOrientationSign x d S hS anchor hn G part i z)^2 = 1 := by
  cases part with
  | outgoingCap => exact P037OutgoingCalibration.coordinateSign_square x d n hn i z
  | incomingCap =>
      letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
      exact P037GlobalCalibration.coordinateSign_square (𝓡 4)
        (P037IncomingCalibration.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le)
        (P037IncomingGeometry.radialDiffeomorph x d G.gamma G.gamma_pos G.gamma_lt_width.le) i z
  | outgoingCylinder => exact P037ProductCalibration.outgoingCylinder_square x d n hn i z
  | incomingCylinder => exact P037ProductCalibration.incomingCylinder_square i z

theorem originalOrientationSign_locallyConstant (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) :
    ∀ᶠ w in 𝓝 z, originalOrientationSign x d S hS anchor hn G part i w =
      originalOrientationSign x d S hS anchor hn G part i z := by
  cases part with
  | outgoingCap =>
      exact P037OutgoingCalibration.coordinateSign_locallyConstant x d n hn S anchor G i z hz
  | incomingCap =>
      letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
      exact P037GlobalCalibration.coordinateSign_locallyConstant (𝓡 4)
        (P037IncomingCalibration.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le)
        (P037IncomingGeometry.radialDiffeomorph x d G.gamma G.gamma_pos G.gamma_lt_width.le) i z hz
  | outgoingCylinder => exact P037ProductCalibration.outgoingCylinder_locallyConstant x d n hn i z hz
  | incomingCylinder => exact P037ProductCalibration.incomingCylinder_locallyConstant i z hz

theorem originalOrientationSign_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalOrientationSign x d S hS anchor hn G part i) ((A).domain i) := by
  intro z hz
  exact (contDiffAt_const.congr_of_eventuallyEq
    (originalOrientationSign_locallyConstant x d S hS anchor hn G part i z hz)).contDiffWithinAt

/-- The actual calibrated metric Hodge on each unchanged auxiliary raw atlas.
Both signs on the attached outgoing cap and the original cylinder clocks are
inherited from originalOrientationSign; every tangent slot is retained. -/
def originalHodgeTwo : NativeHodgeTwoData A V := by
  cases part with
  | outgoingCap =>
      letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor G
      exact P053CalibratedHodge.hodgeTwo (𝓡 4)
        (outgoingMatchedCharts x d S hS anchor hn G)
        (P037OutgoingAtlas.charts_cover x d n hn S anchor G)
        (fibres x d S hS hAb anchor hn G .outgoingCap)
        (metric x d S hS anchor hn G .outgoingCap)
        (originalOrientationSign x d S hS anchor hn G .outgoingCap)
        (originalOrientationSign_smooth x d S hS anchor hn G .outgoingCap)
        (fun i z _ => originalOrientationSign_square x d S hS anchor hn G .outgoingCap i z)
  | incomingCap =>
      letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
      exact P053CalibratedHodge.hodgeTwo (𝓡 4)
        (incomingMatchedCharts x d S anchor hn G)
        (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)
        (fibres x d S hS hAb anchor hn G .incomingCap)
        (metric x d S hS anchor hn G .incomingCap)
        (originalOrientationSign x d S hS anchor hn G .incomingCap)
        (originalOrientationSign_smooth x d S hS anchor hn G .incomingCap)
        (fun i z _ => originalOrientationSign_square x d S hS anchor hn G .incomingCap i z)
  | outgoingCylinder =>
      letI := outgoingBoundaryChartedSpace x d n hn
      exact P053CalibratedHodge.hodgeTwo OutgoingNativeProductModel
        (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
        (fibres x d S hS hAb anchor hn G .outgoingCylinder)
        (metric x d S hS anchor hn G .outgoingCylinder)
        (originalOrientationSign x d S hS anchor hn G .outgoingCylinder)
        (originalOrientationSign_smooth x d S hS anchor hn G .outgoingCylinder)
        (fun i z _ => originalOrientationSign_square x d S hS anchor hn G .outgoingCylinder i z)
  | incomingCylinder =>
      exact P053CalibratedHodge.hodgeTwo SphereTimeModel
        incomingCylinderChartE4 incomingCylinderCharts_cover
        (fibres x d S hS hAb anchor hn G .incomingCylinder)
        (metric x d S hS anchor hn G .incomingCylinder)
        (originalOrientationSign x d S hS anchor hn G .incomingCylinder)
        (originalOrientationSign_smooth x d S hS anchor hn G .incomingCylinder)
        (fun i z _ => originalOrientationSign_square x d S hS anchor hn G .incomingCylinder i z)

theorem originalHodgeTwo_readback (i : (A).Chart) (z : (A).Model)
    (a : NativeAlternating (A).dimension 2 (V i)) :
    (originalHodgeTwo x d S hS hAb anchor hn G part).star i z a =
      originalStarField x d S hS hAb anchor hn G part i z a := by
  cases part with
  | outgoingCap =>
      letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor G
      exact P053CalibratedHodge.star_readback (𝓡 4)
        (outgoingMatchedCharts x d S hS anchor hn G)
        (P037OutgoingAtlas.charts_cover x d n hn S anchor G)
        (fibres x d S hS hAb anchor hn G .outgoingCap)
        (metric x d S hS anchor hn G .outgoingCap)
        (originalOrientationSign x d S hS anchor hn G .outgoingCap) i z a
  | incomingCap =>
      letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
      exact P053CalibratedHodge.star_readback (𝓡 4)
        (incomingMatchedCharts x d S anchor hn G)
        (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)
        (fibres x d S hS hAb anchor hn G .incomingCap)
        (metric x d S hS anchor hn G .incomingCap)
        (originalOrientationSign x d S hS anchor hn G .incomingCap) i z a
  | outgoingCylinder =>
      letI := outgoingBoundaryChartedSpace x d n hn
      exact P053CalibratedHodge.star_readback OutgoingNativeProductModel
        (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
        (fibres x d S hS hAb anchor hn G .outgoingCylinder)
        (metric x d S hS anchor hn G .outgoingCylinder)
        (originalOrientationSign x d S hS anchor hn G .outgoingCylinder) i z a
  | incomingCylinder =>
      exact P053CalibratedHodge.star_readback SphereTimeModel
        incomingCylinderChartE4 incomingCylinderCharts_cover
        (fibres x d S hS hAb anchor hn G .incomingCylinder)
        (metric x d S hS anchor hn G .incomingCylinder)
        (originalOrientationSign x d S hS anchor hn G .incomingCylinder) i z a

#print axioms originalHodgeTwo
#print axioms originalHodgeTwo_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
