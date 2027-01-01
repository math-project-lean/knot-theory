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

namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "RawCharts" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) RawCharts cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) RawCharts cal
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

local instance incomingPointBoundaryMeasurable : MeasurableSpace IncomingBoundary := borel _
local instance incomingPointBoundaryBorel : BorelSpace IncomingBoundary := ⟨rfl⟩
local instance incomingPointCapMeasurable : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance incomingPointCapBorel : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
variable (capDelta capMu cylinderDelta cylinderMu : ℝ)
local notation "OCap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor B capDelta capMu
local notation "OCyl" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu
local notation "forward" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B
local notation "backward" => P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B
local notation "A" => P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cv
local notation "Z" => P037NativeAtlas.ofDiffeomorphicCover SphereTimeModel D dcv

theorem forward_point (q m : ℕ) (s : P043CoreCapCylinderIncoming.CapCore x d n S hn hS hAb anchor B q)
    (B0 : ℝ) (hB0 : 0≤B0)
    (hb : letI := CS; ∀k≤m,∀i z,z∈(A).domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A gin i z)
        (P043NativeScalarJets.field A gin fN k i z)≤B0)
    (p : IncomingCylinder) (hp : letI := CS;p∈(F).source) :
    letI := CS
    energy OCyl q m (forward q s) p≤(multiplierBudget 4 q m B0)^2*energy OCap q m s (F p) := by
  letI := CS
  exact P043GlobalPartialCopyPointEnergy.point_bound (m:=4) x d S hS hAb anchor
    (𝓡 4) SphereTimeModel C cv D dcv F s fZ fN
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B) (incoming_f_smooth x d n S hn anchor B) hfZ hfN (P043CoreCapCylinderIncoming.match_source x d n S hn anchor B) gin gout
    (energy OCap q m s) (energy OCyl q m (forward q s)) m
    (energy_read OCap q m s) (energy_read OCyl q m (forward q s))
    (P043GlobalCapCylinderMetric.Incoming.geometry x d n hn S hS anchor B) B0 hB0 hb p hp

theorem forward_zero (q m : ℕ) (s : P043CoreCapCylinderIncoming.CapCore x d n S hn hS hAb anchor B q)
    (p : IncomingCylinder) (hp : letI := CS;p∉(F).source) :
    letI := CS; energy OCyl q m (forward q s) p=0 := by
  letI := CS
  exact P043GlobalPartialCopyPointEnergy.energy_zero (m:=4) x d S hS hAb anchor
    (𝓡 4) SphereTimeModel C cv D dcv F s fZ fN
    (incoming_f_smooth x d n S hn anchor B) hfZ hfN (P043CoreCapCylinderIncoming.match_source x d n S hn anchor B) gout
    (energy OCyl q m (forward q s)) m (energy_read OCyl q m (forward q s)) p hp

theorem inverse_point (q m : ℕ) (s : P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor q)
    (B0 : ℝ) (hB0 : 0≤B0)
    (hb : ∀k≤m,∀i z,z∈(Z).domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame Z gout i z)
        (P043NativeScalarJets.field Z gout fZ k i z)≤B0)
    (p : ActualIncomingNativeCap x d) (hp : letI := CS;p∈(F).target) :
    letI := CS
    energy OCap q m (backward q s) p≤(multiplierBudget 4 q m B0)^2*energy OCyl q m s ((F).symm p) := by
  letI := CS
  exact P043GlobalPartialCopyPointEnergy.point_bound (m:=4) x d S hS hAb anchor
    SphereTimeModel (𝓡 4) D dcv C cv (F).symm s fN fZ
    (incoming_f_smooth x d n S hn anchor B) (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B) hfN hfZ (P043CoreCapCylinderIncoming.match_target x d n S hn anchor B) gout gin
    (energy OCyl q m s) (energy OCap q m (backward q s)) m
    (energy_read OCyl q m s) (energy_read OCap q m (backward q s))
    (P043GlobalCapCylinderMetric.Incoming.inverse_geometry x d n hn S hS anchor B) B0 hB0 hb p hp

theorem inverse_zero (q m : ℕ) (s : P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor q)
    (p : ActualIncomingNativeCap x d) (hp : letI := CS;p∉(F).target) :
    letI := CS; energy OCap q m (backward q s) p=0 := by
  letI := CS
  exact P043GlobalPartialCopyPointEnergy.energy_zero (m:=4) x d S hS hAb anchor
    SphereTimeModel (𝓡 4) D dcv C cv (F).symm s fN fZ
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B) hfN hfZ (P043CoreCapCylinderIncoming.match_target x d n S hn anchor B) gin
    (energy OCap q m (backward q s)) m (energy_read OCap q m (backward q s)) p hp


#print axioms forward_point
#print axioms forward_zero
#print axioms inverse_point
#print axioms inverse_zero
end Incoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderNativeBound
