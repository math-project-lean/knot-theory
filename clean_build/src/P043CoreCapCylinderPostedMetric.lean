import P043CoreCapCylinderFullTailMetric
import P043CoreCapCylinderRefinedMetric
import P043RotationIncomingCylinderPosting
import P043RotationOutgoingCylinderPosting

/-! The full-tail metric and orientation are read through the genuine
native cap posting, before applying the original positive refinement. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPostedMetric
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037ActualNative P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P037BandCoordinates P037ProductCalibration P037OutgoingCalibration
open P043CoreCapCylinderRefinedMetric

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

section Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "D" => incomingCylinderChartE4
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "f" ia => P037IncomingShort.tailChart x d B.gamma B.gamma_pos ia

def incomingRaw (ia : IncomingChartIndex×ℝ) : letI := CS;
    PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ := by
  letI := CS
  exact transition (𝓡 4) SphereTimeModel C D (F).symm (.inr ia) (ia.1,-ia.2)

theorem incoming_function (ia : IncomingChartIndex×ℝ) : letI := CS;
    (incomingRaw x d n hn S anchor B ia : E4→E4)=
      P043CoreCapCylinderFullTail.incomingTransition x d n hn S anchor B ia := by
  letI := CS
  funext z
  change D (ia.1,-ia.2)
      (P043RotationIncomingCylinderPosting.fromCap x d n S hn anchor B
        (shortTailPoint x d B.gamma B.gamma_lt_width.le ((f ia).symm z)))=
    D (ia.1,-ia.2)
      (P043RotationClockPosting.tailToCylinder (𝓡 3) B.gamma ((f ia).symm z))
  rw [P043RotationIncomingCylinderPosting.fromCap_posted]
  rfl

theorem incoming_source (ia : IncomingChartIndex×ℝ) (z : E4)
    (hz : letI := CS;z∈(incomingRaw x d n hn S anchor B ia).source) :
    z∈(P043CoreCapCylinderFullTail.incomingTransition x d n hn S anchor B ia).source := by
  letI := CS
  have hc := hz.2.2
  change P043RotationIncomingCylinderPosting.fromCap x d n S hn anchor B
    (shortTailPoint x d B.gamma B.gamma_lt_width.le ((f ia).symm z))∈(D (ia.1,-ia.2)).source at hc
  rw [P043RotationIncomingCylinderPosting.fromCap_posted] at hc
  refine ⟨⟨hz.1,?_⟩,hc⟩
  have ht : (f ia).symm z∈(P043RotationClockPosting.tailToCylinder (𝓡 3) B.gamma).source := by
    rw [P043RotationClockPosting.tailToCylinder_source]
    trivial
  exact ht

theorem incoming_value (ia : IncomingChartIndex×ℝ) (z : E4)
    (hz : letI := CS;z∈(incomingRaw x d n hn S anchor B ia).source) : letI := CS;
    incomingRaw x d n hn S anchor B ia z=reflectedCoordinate 2 z := by
  letI := CS
  rw [incoming_function]
  exact P043CoreCapCylinderFullTail.incoming_value x d n hn S anchor B ia z
    (incoming_source x d n hn S anchor B ia z hz)

theorem incoming_derivative (ia : IncomingChartIndex×ℝ) (z : E4)
    (hz : letI := CS;z∈(incomingRaw x d n hn S anchor B ia).source) : letI := CS;
    fderiv ℝ (incomingRaw x d n hn S anchor B ia) z=tangentReflection.toContinuousLinearMap := by
  letI := CS
  rw [incoming_function]
  exact P043CoreCapCylinderFullTail.incoming_derivative x d n hn S anchor B ia z
    (incoming_source x d n hn S anchor B ia z hz)

theorem incoming_metric (ia : IncomingChartIndex×ℝ) (z : E4)
    (hz : letI := CS;z∈(incomingRaw x d n hn S anchor B ia).source) (v w : E4) : letI := CS;
    (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (ia.1,-ia.2)
      (incomingRaw x d n hn S anchor B ia z)
      (fderiv ℝ (incomingRaw x d n hn S anchor B ia) z v)
      (fderiv ℝ (incomingRaw x d n hn S anchor B ia) z w)=
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z v w := by
  letI := CS
  have he := congrArg₂
    (fun (p : E4) (T : E4→L[ℝ]E4)=>
      (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (ia.1,-ia.2) p (T v) (T w))
    (incoming_value x d n hn S anchor B ia z hz)
    (incoming_derivative x d n hn S anchor B ia z hz)
  exact he.trans (P043CoreCapCylinderFullTail.incoming_metric x d n hn S anchor B hS ia z
    (incoming_source x d n hn S anchor B ia z hz) v w)

theorem incoming_calibrated (ia : IncomingChartIndex×ℝ) (z : E4)
    (hz : letI := CS;z∈(incomingRaw x d n hn S anchor B ia).source) : letI := CS;
    0 < incomingCylinderSign (ia.1,-ia.2) (incomingRaw x d n hn S anchor B ia z) *
      (fderiv ℝ (incomingRaw x d n hn S anchor B ia) z).det *
      P037GlobalCalibration.coordinateSign (𝓡 4) C
        (radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le) (.inr ia) z := by
  letI := CS
  rw [incoming_value x d n hn S anchor B ia z hz,
    incoming_derivative x d n hn S anchor B ia z hz,
    P037IncomingTailCalibration.coordinateSign_tail x d B.gamma B.gamma_pos B.gamma_lt_width.le ia z hz.1]
  exact P043CoreCapCylinderFullTail.incoming_calibrated ia z
end Incoming

section Outgoing
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "D" => outgoingCylinderChartE4 x d n hn
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "f" ia => P037OutgoingAtlas.tailChart x d n hn S anchor B ia

def outgoingRaw (ia : OutgoingChartIndex x d n hn×ℝ) : letI := CS;
    PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ := by
  letI := CS
  exact transition (𝓡 4) OutgoingNativeProductModel C D (F).symm (.inr ia) (ia.1,-ia.2)

theorem outgoing_function (ia : OutgoingChartIndex x d n hn×ℝ) : letI := CS;
    (outgoingRaw x d n hn S anchor B hS ia : E4→E4)=
      P043CoreCapCylinderFullTail.outgoingTransition x d n hn S anchor B ia := by
  letI := CS
  funext z
  change D (ia.1,-ia.2)
      (P043RotationOutgoingCylinderPosting.fromCap x d n hn S anchor B hS
        (Geometry.GG40OutgoingAuxiliary.actualGG40SignedTailPosting x d n hn S anchor B ((f ia).symm z)))=
    D (ia.1,-ia.2)
      (P043RotationClockPosting.tailToCylinder 𝓘(ℝ,BoundaryCoord) B.gamma ((f ia).symm z))
  rw [P043RotationOutgoingCylinderPosting.fromCap_posted]
  rfl

theorem outgoing_source (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4)
    (hz : letI := CS;z∈(outgoingRaw x d n hn S anchor B hS ia).source) :
    z∈(P043CoreCapCylinderFullTail.outgoingTransition x d n hn S anchor B ia).source := by
  letI := CS
  have hc := hz.2.2
  change P043RotationOutgoingCylinderPosting.fromCap x d n hn S anchor B hS
    (Geometry.GG40OutgoingAuxiliary.actualGG40SignedTailPosting x d n hn S anchor B ((f ia).symm z))∈
      (D (ia.1,-ia.2)).source at hc
  rw [P043RotationOutgoingCylinderPosting.fromCap_posted] at hc
  refine ⟨⟨hz.1,?_⟩,hc⟩
  have ht : (f ia).symm z∈(P043RotationClockPosting.tailToCylinder 𝓘(ℝ,BoundaryCoord) B.gamma).source := by
    rw [P043RotationClockPosting.tailToCylinder_source]
    trivial
  exact ht

theorem outgoing_value (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4)
    (hz : letI := CS;z∈(outgoingRaw x d n hn S anchor B hS ia).source) : letI := CS;
    outgoingRaw x d n hn S anchor B hS ia z=reflectedCoordinate 2 z := by
  letI := CS
  rw [outgoing_function]
  exact P043CoreCapCylinderFullTail.outgoing_value x d n hn S anchor B ia z
    (outgoing_source x d n hn S anchor B hS ia z hz)

theorem outgoing_derivative (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4)
    (hz : letI := CS;z∈(outgoingRaw x d n hn S anchor B hS ia).source) : letI := CS;
    fderiv ℝ (outgoingRaw x d n hn S anchor B hS ia) z=tangentReflection.toContinuousLinearMap := by
  letI := CS
  rw [outgoing_function]
  exact P043CoreCapCylinderFullTail.outgoing_derivative x d n hn S anchor B ia z
    (outgoing_source x d n hn S anchor B hS ia z hz)

theorem outgoing_metric (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4)
    (hz : letI := CS;z∈(outgoingRaw x d n hn S anchor B hS ia).source) (v w : E4) : letI := CS;
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (ia.1,-ia.2)
      (outgoingRaw x d n hn S anchor B hS ia z)
      (fderiv ℝ (outgoingRaw x d n hn S anchor B hS ia) z v)
      (fderiv ℝ (outgoingRaw x d n hn S anchor B hS ia) z w)=
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z v w := by
  letI := CS
  have he := congrArg₂
    (fun (p : E4) (T : E4→L[ℝ]E4)=>
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (ia.1,-ia.2) p (T v) (T w))
    (outgoing_value x d n hn S anchor B hS ia z hz)
    (outgoing_derivative x d n hn S anchor B hS ia z hz)
  exact he.trans (P043CoreCapCylinderFullTail.outgoing_metric x d n hn S anchor B hS ia z
    (outgoing_source x d n hn S anchor B hS ia z hz) v w)

theorem outgoing_calibrated (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4)
    (hz : letI := CS;z∈(outgoingRaw x d n hn S anchor B hS ia).source) : letI := CS;
    0 < outgoingCylinderSign x d n hn (ia.1,-ia.2) (outgoingRaw x d n hn S anchor B hS ia z) *
      (fderiv ℝ (outgoingRaw x d n hn S anchor B hS ia) z).det *
      P037OutgoingCalibration.coordinateSign x d n hn (.inr ia) z := by
  letI := CS
  rw [outgoing_value x d n hn S anchor B hS ia z hz,
    outgoing_derivative x d n hn S anchor B hS ia z hz]
  exact P043CoreCapCylinderFullTail.outgoing_calibrated x d n hn ia z
end Outgoing

#print axioms incoming_metric
#print axioms incoming_calibrated
#print axioms outgoing_metric
#print axioms outgoing_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPostedMetric
