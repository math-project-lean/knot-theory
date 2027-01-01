import P037RefinedLowHodgeReadout
import P037ActualOrientedReadout

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualHodgeRefinement
open Geometry Geometry.GG41Original Geometry.GG41Product
open P037OriginalFlat P037NativeAtlas P037ActualNative P037ProductCalibration
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section PositiveAgreement
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (b : Module.Basis (Fin 4) ℝ X) (g : X →L[ℝ] X →L[ℝ] ℝ)

/-- Unit calibration is the genuine positive zero-to-four metric Hodge. -/
theorem positiveHodge0_eq (t : X [⋀^Fin 0]→L[ℝ] V) :
    P037Hodge.calibratedHodge0 b g 1 t =
      P026Hodge.topForm b (P026Hodge.tensorZeroHodge b g t) := by
  simp only [P037Hodge.calibratedHodge0, P037Hodge.calibratedZero,
    P026Hodge.tensorZeroHodge, P026Hodge.zeroHodge, one_mul]

/-- Unit calibration is the genuine positive one-to-three metric Hodge. -/
theorem positiveHodge1_eq (t : X [⋀^Fin 1]→L[ℝ] V) :
    P037Hodge.calibratedHodge1 b g 1 t =
      P026Hodge.threeForm b (P026Hodge.tensorOneHodge b g t) := by
  simp only [P037Hodge.calibratedHodge1, P037Hodge.calibratedOne,
    P026Hodge.tensorOneHodge, P026Hodge.oneHodge, one_mul]
end PositiveAgreement

def incomingCap_hodge0 :=
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  P037RefinedHodge.actual_hodge0_readback (V := V) (𝓡 4) (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingCalibration.sign x d B.gamma B.gamma_pos B.gamma_lt_width.le) (P037IncomingCalibration.sign_locallyConstant x d B.gamma B.gamma_pos B.gamma_lt_width.le) (P037GlobalCalibration.coordinateSign (𝓡 4)
      (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      (P037IncomingGeometry.radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le)) (fun _ _ => rfl)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le) (P037IncomingMetric.nativeMetric x d n hn S anchor B hS)

def incomingCap_hodge1 :=
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  P037RefinedHodge.actual_hodge1_readback (V := V) (𝓡 4) (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingCalibration.sign x d B.gamma B.gamma_pos B.gamma_lt_width.le) (P037IncomingCalibration.sign_locallyConstant x d B.gamma B.gamma_pos B.gamma_lt_width.le) (P037GlobalCalibration.coordinateSign (𝓡 4)
      (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      (P037IncomingGeometry.radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le)) (fun _ _ => rfl)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le) (P037IncomingMetric.nativeMetric x d n hn S anchor B hS)

def incomingCap_hodge2 :=
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  P037RefinedHodge.actual_hodge_readback (V := V) (𝓡 4) (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingCalibration.sign x d B.gamma B.gamma_pos B.gamma_lt_width.le) (P037IncomingCalibration.sign_locallyConstant x d B.gamma B.gamma_pos B.gamma_lt_width.le) (P037GlobalCalibration.coordinateSign (𝓡 4)
      (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      (P037IncomingGeometry.radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le)) (fun _ _ => rfl)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le) (P037IncomingMetric.nativeMetric x d n hn S anchor B hS)

def outgoingCap_hodge0 :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  P037RefinedHodge.actual_hodge0_readback (V := V) (𝓡 4) (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
    (P037OutgoingCalibration.sourceSign x d n hn S anchor B hS) (P037OutgoingCalibration.sourceSign_locallyConstant x d n hn S anchor B hS) (P037OutgoingCalibration.coordinateSign x d n hn) (fun _ _ => rfl)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B) (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS)

def outgoingCap_hodge1 :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  P037RefinedHodge.actual_hodge1_readback (V := V) (𝓡 4) (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
    (P037OutgoingCalibration.sourceSign x d n hn S anchor B hS) (P037OutgoingCalibration.sourceSign_locallyConstant x d n hn S anchor B hS) (P037OutgoingCalibration.coordinateSign x d n hn) (fun _ _ => rfl)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B) (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS)

def outgoingCap_hodge2 :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  P037RefinedHodge.actual_hodge_readback (V := V) (𝓡 4) (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS)
    (P037OutgoingCalibration.sourceSign x d n hn S anchor B hS) (P037OutgoingCalibration.sourceSign_locallyConstant x d n hn S anchor B hS) (P037OutgoingCalibration.coordinateSign x d n hn) (fun _ _ => rfl)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B) (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS)

def incomingCylinder_hodge0 :=
  P037RefinedHodge.actual_hodge0_readback (V := V) SphereTimeModel incomingCylinderChartE4
    P037ProductCalibration.incomingCylinderData.sign P037ProductCalibration.incomingCylinderData.locally_constant incomingCylinderSign (fun _ _ => rfl)
    incomingCylinderCharts_cover (P037CylinderMetric.incomingCylinder x d n hn S hS)

def incomingCylinder_hodge1 :=
  P037RefinedHodge.actual_hodge1_readback (V := V) SphereTimeModel incomingCylinderChartE4
    P037ProductCalibration.incomingCylinderData.sign P037ProductCalibration.incomingCylinderData.locally_constant incomingCylinderSign (fun _ _ => rfl)
    incomingCylinderCharts_cover (P037CylinderMetric.incomingCylinder x d n hn S hS)

def incomingCylinder_hodge2 :=
  P037RefinedHodge.actual_hodge_readback (V := V) SphereTimeModel incomingCylinderChartE4
    P037ProductCalibration.incomingCylinderData.sign P037ProductCalibration.incomingCylinderData.locally_constant incomingCylinderSign (fun _ _ => rfl)
    incomingCylinderCharts_cover (P037CylinderMetric.incomingCylinder x d n hn S hS)

def outgoingCylinder_hodge0 :=
  letI := outgoingBoundaryChartedSpace x d n hn
  P037RefinedHodge.actual_hodge0_readback (V := V) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (P037ProductCalibration.outgoingCylinderData x d n hn).sign (P037ProductCalibration.outgoingCylinderData x d n hn).locally_constant (outgoingCylinderSign x d n hn) (fun _ _ => rfl)
    (outgoingCylinderCharts_cover x d hn) (P037CylinderMetric.outgoingCylinder x d n hn S anchor B)

def outgoingCylinder_hodge1 :=
  letI := outgoingBoundaryChartedSpace x d n hn
  P037RefinedHodge.actual_hodge1_readback (V := V) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (P037ProductCalibration.outgoingCylinderData x d n hn).sign (P037ProductCalibration.outgoingCylinderData x d n hn).locally_constant (outgoingCylinderSign x d n hn) (fun _ _ => rfl)
    (outgoingCylinderCharts_cover x d hn) (P037CylinderMetric.outgoingCylinder x d n hn S anchor B)

def outgoingCylinder_hodge2 :=
  letI := outgoingBoundaryChartedSpace x d n hn
  P037RefinedHodge.actual_hodge_readback (V := V) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (P037ProductCalibration.outgoingCylinderData x d n hn).sign (P037ProductCalibration.outgoingCylinderData x d n hn).locally_constant (outgoingCylinderSign x d n hn) (fun _ _ => rfl)
    (outgoingCylinderCharts_cover x d hn) (P037CylinderMetric.outgoingCylinder x d n hn S anchor B)

#print axioms incomingCap_hodge0
#print axioms incomingCap_hodge1
#print axioms incomingCap_hodge2
#print axioms outgoingCap_hodge0
#print axioms outgoingCap_hodge1
#print axioms outgoingCap_hodge2
#print axioms incomingCylinder_hodge0
#print axioms incomingCylinder_hodge1
#print axioms incomingCylinder_hodge2
#print axioms outgoingCylinder_hodge0
#print axioms outgoingCylinder_hodge1
#print axioms outgoingCylinder_hodge2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualHodgeRefinement
