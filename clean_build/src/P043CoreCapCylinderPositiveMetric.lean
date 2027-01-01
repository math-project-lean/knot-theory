import P043CoreCapCylinderPostedMetric
import P037ProductOriented
import P037IncomingOriented
import P053E29OriginalOutgoingOriented


/-! The actual cap/cylinder transition in the unchanged original positive
atlases has the reflected full-tail metric and positive determinant. -/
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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPositiveMetric
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037ActualNative P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P037BandCoordinates P037ProductCalibration P037OutgoingCalibration
open P037OrientedCharts P043CoreCapCylinderRefinedMetric

def reflection (a b : Bool) : E4≃L[ℝ]E4 :=
  (signEquiv (m:=4) a).symm.trans (tangentReflection.trans (signEquiv (m:=4) b))

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

section Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "D" => incomingCylinderChartE4
local notation "cc" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "dc" => incomingCylinderData
local notation "C'" => P037OrientedGeometry.charts (𝓡 4) C cc
local notation "D'" => P037OrientedGeometry.charts SphereTimeModel D dc
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "g" => P037IncomingMetric.nativeMetric x d n hn S anchor B hS
local notation "h" => P037CylinderMetric.incomingCylinder x d n hn S hS
local notation "g'" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "h'" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "ε" => P037GlobalCalibration.coordinateSign (𝓡 4) C
  (radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le)

def incoming (ia : IncomingChartIndex×ℝ) (a b : Bool) : letI := CS;
    PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ := by
  letI := CS
  exact transition (𝓡 4) SphereTimeModel C' D' (F).symm (.inr ia,a) ((ia.1,-ia.2),b)

theorem incoming_raw_source (ia : IncomingChartIndex×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(incoming x d n hn S anchor B ia a b).source) : letI := CS;
    (signEquiv (m:=4) a).symm z∈
      (P043CoreCapCylinderPostedMetric.incomingRaw x d n hn S anchor B ia).source := by
  letI := CS
  exact raw_source (𝓡 4) SphereTimeModel C D (cc).sign (dc).sign
    (cc).locally_constant (dc).locally_constant (F).symm (.inr ia,a) ((ia.1,-ia.2),b) z hz

theorem incoming_derivative (ia : IncomingChartIndex×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(incoming x d n hn S anchor B ia a b).source) : letI := CS;
    fderiv ℝ (incoming x d n hn S anchor B ia a b) z=(reflection a b).toContinuousLinearMap := by
  letI := CS
  have hd := derivative (𝓡 4) SphereTimeModel C D (cc).sign (dc).sign
    (cc).locally_constant (dc).locally_constant (F).symm (.inr ia,a) ((ia.1,-ia.2),b) z hz
  change fderiv ℝ (incoming x d n hn S anchor B ia a b) z=
    (signEquiv (m:=4) b).toContinuousLinearMap.comp
      ((fderiv ℝ (P043CoreCapCylinderPostedMetric.incomingRaw x d n hn S anchor B ia)
        ((signEquiv (m:=4) a).symm z)).comp (signEquiv (m:=4) a).symm.toContinuousLinearMap) at hd
  rw [P043CoreCapCylinderPostedMetric.incoming_derivative x d n hn S anchor B ia _
    (incoming_raw_source x d n hn S anchor B ia a b z hz)] at hd
  exact hd

theorem incoming_metric (ia : IncomingChartIndex×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(incoming x d n hn S anchor B ia a b).source) (v w : E4) : letI := CS;
    (h').tensor ((ia.1,-ia.2),b) (incoming x d n hn S anchor B ia a b z)
      (reflection a b v) (reflection a b w)=(g').tensor (.inr ia,a) z v w := by
  letI := CS
  have hm := metric (𝓡 4) SphereTimeModel C D (cc).sign (dc).sign
    (cc).locally_constant (dc).locally_constant (F).symm
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    incomingCylinderCharts_cover g h (.inr ia,a) ((ia.1,-ia.2),b) z hz
    (fun v w=>P043CoreCapCylinderPostedMetric.incoming_metric x d n hn S anchor B hS ia _
      (incoming_raw_source x d n hn S anchor B ia a b z hz) v w) v w
  change (h').tensor ((ia.1,-ia.2),b) (incoming x d n hn S anchor B ia a b z)
    (fderiv ℝ (incoming x d n hn S anchor B ia a b) z v)
    (fderiv ℝ (incoming x d n hn S anchor B ia a b) z w)=(g').tensor (.inr ia,a) z v w at hm
  have hd := incoming_derivative x d n hn S anchor B ia a b z hz
  have hv := congrArg (fun A : E4→L[ℝ]E4=>A v) hd
  have hw := congrArg (fun A : E4→L[ℝ]E4=>A w) hd
  have hslots := congrArg₂
    (fun v' w' : E4=>(h').tensor ((ia.1,-ia.2),b)
      (incoming x d n hn S anchor B ia a b z) v' w') hv hw
  exact hslots.symm.trans hm

theorem incoming_positive (ia : IncomingChartIndex×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(incoming x d n hn S anchor B ia a b).source) :
    0 < (reflection a b).toLinearMap.det := by
  letI := CS
  have hp := positive (𝓡 4) SphereTimeModel C D (cc).sign (dc).sign
    (cc).locally_constant (dc).locally_constant (F).symm ε incomingCylinderSign
    (fun _ _=>rfl) (fun _ _=>rfl) (.inr ia,a) ((ia.1,-ia.2),b) z hz
    (P043CoreCapCylinderPostedMetric.incoming_calibrated x d n hn S anchor B ia _
      (incoming_raw_source x d n hn S anchor B ia a b z hz))
  change 0 < (fderiv ℝ (incoming x d n hn S anchor B ia a b) z).det at hp
  rw [incoming_derivative x d n hn S anchor B ia a b z hz] at hp
  exact hp
end Incoming

section Outgoing
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "D" => outgoingCylinderChartE4 x d n hn
local notation "cc" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "dc" => outgoingCylinderData x d n hn
local notation "C'" => P037OrientedGeometry.charts (𝓡 4) C cc
local notation "D'" => P037OrientedGeometry.charts OutgoingNativeProductModel D dc
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "g" => P037OutgoingMetric.nativeMetric x d n hn S anchor B hS
local notation "h" => P037CylinderMetric.outgoingCylinder x d n hn S anchor B
local notation "g'" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "h'" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B

def outgoing (ia : OutgoingChartIndex x d n hn×ℝ) (a b : Bool) : letI := CS;
    PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ := by
  letI := CS
  exact transition (𝓡 4) OutgoingNativeProductModel C' D' (F).symm (.inr ia,a) ((ia.1,-ia.2),b)

theorem outgoing_raw_source (ia : OutgoingChartIndex x d n hn×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(outgoing x d n hn S anchor B hS ia a b).source) : letI := CS;
    (signEquiv (m:=4) a).symm z∈
      (P043CoreCapCylinderPostedMetric.outgoingRaw x d n hn S anchor B hS ia).source := by
  letI := CS
  exact raw_source (𝓡 4) OutgoingNativeProductModel C D (cc).sign (dc).sign
    (cc).locally_constant (dc).locally_constant (F).symm (.inr ia,a) ((ia.1,-ia.2),b) z hz

theorem outgoing_derivative (ia : OutgoingChartIndex x d n hn×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(outgoing x d n hn S anchor B hS ia a b).source) : letI := CS;
    fderiv ℝ (outgoing x d n hn S anchor B hS ia a b) z=(reflection a b).toContinuousLinearMap := by
  letI := CS
  have hd := derivative (𝓡 4) OutgoingNativeProductModel C D (cc).sign (dc).sign
    (cc).locally_constant (dc).locally_constant (F).symm (.inr ia,a) ((ia.1,-ia.2),b) z hz
  change fderiv ℝ (outgoing x d n hn S anchor B hS ia a b) z=
    (signEquiv (m:=4) b).toContinuousLinearMap.comp
      ((fderiv ℝ (P043CoreCapCylinderPostedMetric.outgoingRaw x d n hn S anchor B hS ia)
        ((signEquiv (m:=4) a).symm z)).comp (signEquiv (m:=4) a).symm.toContinuousLinearMap) at hd
  rw [P043CoreCapCylinderPostedMetric.outgoing_derivative x d n hn S anchor B hS ia _
    (outgoing_raw_source x d n hn S anchor B hS ia a b z hz)] at hd
  exact hd

theorem outgoing_metric (ia : OutgoingChartIndex x d n hn×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(outgoing x d n hn S anchor B hS ia a b).source) (v w : E4) : letI := CS;
    (h').tensor ((ia.1,-ia.2),b) (outgoing x d n hn S anchor B hS ia a b z)
      (reflection a b v) (reflection a b w)=(g').tensor (.inr ia,a) z v w := by
  letI := CS
  have hm := metric (𝓡 4) OutgoingNativeProductModel C D (cc).sign (dc).sign
    (cc).locally_constant (dc).locally_constant (F).symm
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (outgoingCylinderCharts_cover x d hn) g h (.inr ia,a) ((ia.1,-ia.2),b) z hz
    (fun v w=>P043CoreCapCylinderPostedMetric.outgoing_metric x d n hn S anchor B hS ia _
      (outgoing_raw_source x d n hn S anchor B hS ia a b z hz) v w) v w
  change (h').tensor ((ia.1,-ia.2),b) (outgoing x d n hn S anchor B hS ia a b z)
    (fderiv ℝ (outgoing x d n hn S anchor B hS ia a b) z v)
    (fderiv ℝ (outgoing x d n hn S anchor B hS ia a b) z w)=(g').tensor (.inr ia,a) z v w at hm
  rw [outgoing_derivative x d n hn S anchor B hS ia a b z hz] at hm
  exact hm

theorem outgoing_positive (ia : OutgoingChartIndex x d n hn×ℝ) (a b : Bool) (z : E4)
    (hz : letI := CS;z∈(outgoing x d n hn S anchor B hS ia a b).source) :
    0 < (reflection a b).toLinearMap.det := by
  letI := CS
  have hp := positive (𝓡 4) OutgoingNativeProductModel C D (cc).sign (dc).sign
    (cc).locally_constant (dc).locally_constant (F).symm
    (P037OutgoingCalibration.coordinateSign x d n hn) (outgoingCylinderSign x d n hn)
    (fun _ _=>rfl) (fun _ _=>rfl) (.inr ia,a) ((ia.1,-ia.2),b) z hz
    (P043CoreCapCylinderPostedMetric.outgoing_calibrated x d n hn S anchor B hS ia _
      (outgoing_raw_source x d n hn S anchor B hS ia a b z hz))
  change 0 < (fderiv ℝ (outgoing x d n hn S anchor B hS ia a b) z).det at hp
  rw [outgoing_derivative x d n hn S anchor B hS ia a b z hz] at hp
  exact hp
end Outgoing

#print axioms incoming_metric
#print axioms incoming_positive
#print axioms outgoing_metric
#print axioms outgoing_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPositiveMetric
