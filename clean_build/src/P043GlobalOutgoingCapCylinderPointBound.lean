import P043GlobalCapCylinderMetric
import P043GlobalOrderedChannelEnergy
import P043GlobalPartialMeasureIntegration
import P043CoreCapCylinderMeasure
import P043CapCutoffCovariantBounds
import P043N01CapWeights
import P043CoreCapCylinderIncoming
import P043CoreCapCylinderOutgoing

/-! Forward genuine scalar/SD2 maps on the unchanged original positive
cap/cylinder covers. The actual chart isometries are constructed on the
full short-tail domain; no geometric or Hodge premise is supplied by a
caller. The physical quotient wrappers are a separate exact type step. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderNativeBound
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy P043RotationPhysicalCutoff
open P043CoreCapCylinderPositiveMetric P043GlobalPartialCopyPointEnergy
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

open P043GlobalOrderedChannelEnergy P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Outgoing
local instance outgoingPointBoundaryT2 : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance outgoingPointBoundaryCharted : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance outgoingPointCapT2 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "RawCharts" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) RawCharts cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) RawCharts cal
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

local instance outgoingPointBoundaryMeasurable : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance outgoingPointBoundaryBorel : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance outgoingPointCapMeasurable : MeasurableSpace N := borel _
local instance outgoingPointCapBorel : BorelSpace N := ⟨rfl⟩
variable (capDelta capMu cylinderDelta cylinderMu : ℝ)
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor B capDelta capMu
local notation "OCyl" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu
local notation "forward" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B
local notation "backward" => P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B
local notation "A" => P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cv
local notation "Z" => P037NativeAtlas.ofDiffeomorphicCover OutgoingNativeProductModel D dcv

theorem forward_point (q m : ℕ) (s : P043CoreCapCylinderOutgoing.CapCore x d n S hn hS hAb anchor B q)
    (B0 : ℝ) (hB0 : 0≤B0)
    (hb : letI := CS; ∀k≤m,∀i z,z∈(A).domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A gin i z)
        (P043NativeScalarJets.field A gin fN k i z)≤B0)
    (p : OutgoingCylinder x d n) (hp : letI := CS;p∈(F).source) :
    letI := CS
    energy OCyl q m (forward q s) p≤(multiplierBudget 4 q m B0)^2*energy OCap q m s (F p) := by
  letI := CS
  exact P043GlobalPartialCopyPointEnergy.point_bound (m:=4) x d S hS hAb anchor
    (𝓡 4) OutgoingNativeProductModel C cv D dcv F s fZ fN
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS) (outgoing_f_smooth x d n S hn anchor B hS) hfZ hfN (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor B) gin gout
    (energy OCap q m s) (energy OCyl q m (forward q s)) m
    (energy_read OCap q m s) (energy_read OCyl q m (forward q s))
    (P043GlobalCapCylinderMetric.Outgoing.geometry x d n hn S hS anchor B) B0 hB0 hb p hp

theorem forward_zero (q m : ℕ) (s : P043CoreCapCylinderOutgoing.CapCore x d n S hn hS hAb anchor B q)
    (p : OutgoingCylinder x d n) (hp : letI := CS;p∉(F).source) :
    letI := CS; energy OCyl q m (forward q s) p=0 := by
  letI := CS
  exact P043GlobalPartialCopyPointEnergy.energy_zero (m:=4) x d S hS hAb anchor
    (𝓡 4) OutgoingNativeProductModel C cv D dcv F s fZ fN
    (outgoing_f_smooth x d n S hn anchor B hS) hfZ hfN (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor B) gout
    (energy OCyl q m (forward q s)) m (energy_read OCyl q m (forward q s)) p hp

theorem inverse_point (q m : ℕ) (s : P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor q)
    (B0 : ℝ) (hB0 : 0≤B0)
    (hb : ∀k≤m,∀i z,z∈(Z).domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame Z gout i z)
        (P043NativeScalarJets.field Z gout fZ k i z)≤B0)
    (p : N) (hp : letI := CS;p∈(F).target) :
    letI := CS
    energy OCap q m (backward q s) p≤(multiplierBudget 4 q m B0)^2*energy OCyl q m s ((F).symm p) := by
  letI := CS
  exact P043GlobalPartialCopyPointEnergy.point_bound (m:=4) x d S hS hAb anchor
    OutgoingNativeProductModel (𝓡 4) D dcv C cv (F).symm s fN fZ
    (outgoing_f_smooth x d n S hn anchor B hS) (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS) hfN hfZ (P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor B) gout gin
    (energy OCyl q m s) (energy OCap q m (backward q s)) m
    (energy_read OCyl q m s) (energy_read OCap q m (backward q s))
    (P043GlobalCapCylinderMetric.Outgoing.inverse_geometry x d n hn S hS anchor B) B0 hB0 hb p hp

theorem inverse_zero (q m : ℕ) (s : P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor q)
    (p : N) (hp : letI := CS;p∉(F).target) :
    letI := CS; energy OCap q m (backward q s) p=0 := by
  letI := CS
  exact P043GlobalPartialCopyPointEnergy.energy_zero (m:=4) x d S hS hAb anchor
    OutgoingNativeProductModel (𝓡 4) D dcv C cv (F).symm s fN fZ
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS) hfN hfZ (P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor B) gin
    (energy OCap q m (backward q s)) m (energy_read OCap q m (backward q s)) p hp


#print axioms forward_point
#print axioms forward_zero
#print axioms inverse_point
#print axioms inverse_zero
end Outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderNativeBound
