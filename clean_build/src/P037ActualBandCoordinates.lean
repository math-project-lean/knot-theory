import P037BandCoordinateGeneral
import P037ActualBandDiffeomorphs
import P037ActualCylinderMetrics
import P037OriginalProductCalibration
import P037OutgoingGlobalCalibration

/-! The exact chart expression of the genuine cap/cylinder band copy.
Both metric slots and the physical calibration use the actual reflection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
open P037OpenPartial P037BandPoints P037MetricGluing P037BandMaps P037NativeAtlas
open P037OutgoingCalibration P037Matching P037Hodge
open Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG41Original
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry


open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricWindows001
open Geometry.GG41 Geometry.GG25Canonical
open P037ActualNative P037ProductCalibration
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)


/-- The actual outgoing signed-tail chart followed by the actual raw-cylinder chart. -/
def outgoingTransition (ia : OutgoingChartIndex x d n hn × ℝ) :=
  actualTransition 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos
    (P037OutgoingAtlas.tailChart x d n hn S anchor B ia)
    (outgoingCylinderChartE4 x d n hn (ia.1,-ia.2))


theorem outgoingTransition_value (ia : OutgoingChartIndex x d n hn × ℝ)
    (z : E4) (hz : z ∈ (outgoingTransition x d n hn S anchor B ia).source) :
    outgoingTransition x d n hn S anchor B ia z = reflectedCoordinate 2 z := by
  exact actualTransition_value _ _ _ _ _ (outgoingFixedBoundaryChart x d n hn ia.1) ia.2
    (fun _ => rfl) (fun _ => by simp only [sub_eq_add_neg];rfl) z hz


theorem outgoingTransition_derivative (ia : OutgoingChartIndex x d n hn × ℝ)
    (z : E4) (hz : z ∈ (outgoingTransition x d n hn S anchor B ia).source) :
    fderiv ℝ (outgoingTransition x d n hn S anchor B ia) z = tangentReflection.toContinuousLinearMap := by
  exact actualTransition_derivative _ _ _ _ _ (outgoingFixedBoundaryChart x d n hn ia.1) ia.2
    (fun _ => rfl) (fun _ => by simp only [sub_eq_add_neg];rfl) z hz


theorem outgoingTransition_metric (ia : OutgoingChartIndex x d n hn × ℝ)
    (z : E4) (hz : z ∈ (outgoingTransition x d n hn S anchor B ia).source) (v w : E4) :
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (ia.1,-ia.2)
      (reflectedCoordinate 2 z) (tangentReflection v) (tangentReflection w) =
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z v w := by
  exact actualTransition_metric _ _ _ _ _ (outgoingBoundaryMetric x d n hn B.g)
    (outgoingFixedBoundaryChart x d n hn ia.1) ia.2
    (fun _ => rfl) (fun _ => by simp only [sub_eq_add_neg];rfl) z hz v w


theorem outgoingTransition_calibrated (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4) :
    0 < outgoingCylinderSign x d n hn (ia.1,-ia.2) (reflectedCoordinate 2 z) *
      tangentReflection.toLinearMap.det * P037OutgoingCalibration.tailSign x d n hn ia z := by
  exact transition_calibrated (outgoingBoundaryOrientation x d n hn ia.1.val)
    (outgoingBoundaryOrientation_sq x d n hn ia.1.val) z


/-- The actual incoming short atlas is used, including its original tail inclusion. -/
def incomingTransition (ia : IncomingChartIndex × ℝ) :=
  actualTransition (𝓡 3) B.gamma B.gamma_pos
    (P037IncomingShort.tailChart x d B.gamma B.gamma_pos ia)
    (incomingCylinderChartE4 (ia.1,-ia.2))


theorem incomingTailChart_value (ia : IncomingChartIndex × ℝ)
    (q : P037IncomingShort.ShortTail B.gamma) :
    P037IncomingShort.tailChart x d B.gamma B.gamma_pos ia q =
      originalProductCoordinates.symm (incomingFixedBoundaryChart ia.1 q.1,q.2.val+ia.2) := by
  change P037IncomingGeometry.tailChart x d ia
    (P037IncomingShort.tailInclusionDiffeomorph x d B.gamma B.gamma_pos q) = _
  rw [P037IncomingShort.tailInclusionDiffeomorph_value x d B.gamma B.gamma_pos B.gamma_lt_width.le]
  rfl


theorem incomingTransition_value (ia : IncomingChartIndex × ℝ)
    (z : E4) (hz : z ∈ (incomingTransition x d n hn S anchor B ia).source) :
    incomingTransition x d n hn S anchor B ia z = reflectedCoordinate 2 z := by
  exact actualTransition_value _ _ _ _ _ (incomingFixedBoundaryChart ia.1) ia.2
    (incomingTailChart_value x d n hn S anchor B ia)
    (fun _ => by simp only [sub_eq_add_neg];rfl) z hz


theorem incomingTransition_derivative (ia : IncomingChartIndex × ℝ)
    (z : E4) (hz : z ∈ (incomingTransition x d n hn S anchor B ia).source) :
    fderiv ℝ (incomingTransition x d n hn S anchor B ia) z = tangentReflection.toContinuousLinearMap := by
  exact actualTransition_derivative _ _ _ _ _ (incomingFixedBoundaryChart ia.1) ia.2
    (incomingTailChart_value x d n hn S anchor B ia)
    (fun _ => by simp only [sub_eq_add_neg];rfl) z hz


theorem incomingTransition_metric (ia : IncomingChartIndex × ℝ)
    (z : E4) (hz : z ∈ (incomingTransition x d n hn S anchor B ia).source) (v w : E4) :
    (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (ia.1,-ia.2)
      (reflectedCoordinate 2 z) (tangentReflection v) (tangentReflection w) =
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS).tensor (.inr ia) z v w := by
  exact actualTransition_metric _ _ _ _ _ (incomingNativeBoundaryTensor x d S hn)
    (incomingFixedBoundaryChart ia.1) ia.2
    (incomingTailChart_value x d n hn S anchor B ia)
    (fun _ => by simp only [sub_eq_add_neg];rfl) z hz v w


theorem incomingTransition_calibrated (ia : IncomingChartIndex × ℝ) (z : E4) :
    0 < incomingCylinderSign (ia.1,-ia.2) (reflectedCoordinate 2 z) *
      tangentReflection.toLinearMap.det * (-incomingCylinderSign ia z) := by
  exact transition_calibrated (incomingFixedOrientationSign ia.1) (incomingFixedOrientationSign_sq ia.1) z

#print axioms outgoingTransition_value
#print axioms outgoingTransition_derivative
#print axioms outgoingTransition_metric
#print axioms outgoingTransition_calibrated
#print axioms incomingTransition_value
#print axioms incomingTransition_derivative
#print axioms incomingTransition_metric
#print axioms incomingTransition_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
