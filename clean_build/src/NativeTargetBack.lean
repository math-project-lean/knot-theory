import K036OutgoingMixed
import ReverseMatched
import CapSupport
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace Knot036.Back
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Knot036.Return
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy P043RotationPhysicalCutoff
open P043CoreCapCylinderTargetGeometry P043CoreCapCylinderPositiveMetric
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

set_option linter.unusedSectionVars false
namespace Incoming

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "dcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "gin" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "gout" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B
local notation "hfN" => P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B
local notation "hfZ" => P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B



variable (capDelta cylinderDelta cylinderMu : ℝ)
local notation "Yc" => (P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu)
local notation "Wc" => (P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B capDelta)
def toCap :
    (Yc).TargetCore →ₗ[ℝ] (Wc).TargetCore := by
  letI := CS
  k036_done P043CoreCapCylinderTargetTransport.linear x d S hS hAb anchor SphereTimeModel (𝓡 4) D dcv C cv (F).symm fN fZ
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B) hfN hfZ
    (P043CoreCapCylinderIncoming.match_target x d n S hn anchor B) gout gin (P037IncomingOriented.laws x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (reverse_matched (𝓡 4) SphereTimeModel C cv D dcv F gin gout
      (P043CoreCapCylinderNativeTarget.Incoming.geometry x d n hn S hS anchor B) fN hfN)

theorem scalar_read (s : (Yc).TargetCore) :
    ((toCap x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu) s).1 = Knot036.Atlas.runLinear (P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B 0) s.1 := rfl

theorem ordered_two_read (s : (Yc).TargetCore) :
    NativeTargetJets.alternatingCoreToOrdered (Wc).alternating2 ((Wc).ordered 2)
      ((toCap x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu) s).2.val =
    Knot036.Atlas.runLinear (P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B 2)
      (NativeTargetJets.alternatingCoreToOrdered (Yc).alternating2 ((Yc).ordered 2) s.2.val) := by
  letI := CS
  k036_done P043CoreCapCylinderAlternatingTransport.paired_inclusion x d S hS hAb anchor
    SphereTimeModel (𝓡 4) D dcv C cv (F).symm fN fZ
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B) hfN hfZ
    (P043CoreCapCylinderIncoming.match_target x d n S hn anchor B) s.2.val

#print axioms toCap
#print axioms scalar_read
#print axioms ordered_two_read
end Incoming
namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C0" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal
  (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
local notation "D" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "dcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "gin" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "gout" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor B hS
local notation "fZ" => fOutgoing x d n S hn anchor B
local notation "hfN" => P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor B hS
local notation "hfZ" => P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor B hS



variable (capDelta cylinderDelta cylinderMu : ℝ)
local notation "Yc" => (P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu)
local notation "Wc" => (P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B capDelta)
def toCap :
    (Yc).TargetCore →ₗ[ℝ] (Wc).TargetCore := by
  letI := CS
  k036_done P043CoreCapCylinderTargetTransport.linear x d S hS hAb anchor OutgoingNativeProductModel (𝓡 4) D dcv C cv (F).symm fN fZ
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS) hfN hfZ
    (P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor B) gout gin (P037OutgoingOriented.laws x d n hn S anchor B hS)
    (reverse_matched (𝓡 4) OutgoingNativeProductModel C cv D dcv F gin gout
      (P043CoreCapCylinderNativeTarget.Outgoing.geometry x d n hn S hS anchor B) fN hfN)

theorem scalar_read (s : (Yc).TargetCore) :
    ((toCap x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu) s).1 = Knot036.Atlas.runLinear (P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B 0) s.1 := rfl

theorem ordered_two_read (s : (Yc).TargetCore) :
    NativeTargetJets.alternatingCoreToOrdered (Wc).alternating2 ((Wc).ordered 2)
      ((toCap x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu) s).2.val =
    Knot036.Atlas.runLinear (P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B 2)
      (NativeTargetJets.alternatingCoreToOrdered (Yc).alternating2 ((Yc).ordered 2) s.2.val) := by
  letI := CS
  k036_done P043CoreCapCylinderAlternatingTransport.paired_inclusion x d S hS hAb anchor
    OutgoingNativeProductModel (𝓡 4) D dcv C cv (F).symm fN fZ
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS) hfN hfZ
    (P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor B) s.2.val

#print axioms toCap
#print axioms scalar_read
#print axioms ordered_two_read
end Outgoing
end Knot036.Back
end
