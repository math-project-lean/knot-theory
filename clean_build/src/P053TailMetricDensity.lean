import P053OpenSubchartMetric
import P053CylinderMetricDensity

/-! The entire actual short-tail chart, including both sides of its seam,
has the unchanged cylinder Gram density in the same raw coordinates. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053TailDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open P037OpenPartial P037MetricGluing P037ActualNative P037IncomingAuxiliary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

theorem incoming_tensor (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (P037IncomingShort.nativeAtlas x d G.gamma G.gamma_pos G.gamma_lt_width.le).domain (.inr ia)) :
    (P037IncomingMetric.nativeMetric x d n hn S anchor G hS).tensor (.inr ia) z =
      (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor ia z := by
  let l := P037IncomingShort.tailInclusionDiffeomorph x d G.gamma G.gamma_pos
  let hLong : Nonempty (outwardTime x d) := ⟨⟨0,neg_lt_zero.mpr (capAttachmentWidth_pos x d)⟩⟩
  let j := productOpenInclusion (M := UnitS3) (𝓡 3) (outwardTime x d) hLong
  let c := incomingCylinderChartE4 ia
  let gLong := fun p : ActualIncomingTail x d => realProductForm (E := EuclideanSpace ℝ (Fin 3)) (incomingNativeBoundaryTensor x d S hn p.1)
  let gFull := fun p : UnitS3 × ℝ => realProductForm (E := EuclideanSpace ℝ (Fin 3)) (incomingNativeBoundaryTensor x d S hn p.1)
  have hz' : z ∈ (l.trans (j.trans c)).target := hz
  have h1 := P053.OpenSubchartMetric.chartTensor_trans_identity SphereTimeModel
    l (j.trans c) gLong
    (fun p _ => P037IncomingMetric.shortInclusion_derivative x d n hn S anchor G p) z hz'
  have h2 := P053.OpenSubchartMetric.chartTensor_trans_identity SphereTimeModel
    j c gFull (fun p _ => productOpenInclusion_derivative (𝓡 3) (outwardTime x d) hLong p) z hz'.1
  exact h1.trans h2

theorem outgoing_tensor (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (P037OutgoingAtlas.nativeAtlas x d n hn S anchor G hS).domain (.inr ia)) :
    (P037OutgoingMetric.nativeMetric x d n hn S anchor G hS).tensor (.inr ia) z =
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor G).tensor ia z := by
  let j := productOpenInclusion (M := OutgoingBoundary x d n) 𝓘(ℝ,BoundaryCoord) (Geometry.GG40OutgoingAuxiliary.gg40SignedTailTime G.gamma)
    (P037OutgoingAtlas.signedTime_nonempty x d n hn S anchor G)
  let c := outgoingCylinderChartE4 x d n hn ia
  let gFull := fun p : OutgoingBoundary x d n × ℝ =>
    realProductForm (E := BoundaryCoord) (outgoingBoundaryMetric x d n hn G.g p.1)
  exact P053.OpenSubchartMetric.chartTensor_trans_identity OutgoingNativeProductModel
    j c gFull (fun p _ => productOpenInclusion_derivative 𝓘(ℝ,BoundaryCoord)
      (Geometry.GG40OutgoingAuxiliary.gg40SignedTailTime G.gamma)
      (P037OutgoingAtlas.signedTime_nonempty x d n hn S anchor G) p) z hz

theorem incoming_density (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (P037IncomingShort.nativeAtlas x d G.gamma G.gamma_pos G.gamma_lt_width.le).domain (.inr ia)) :
    I06956.metricDensity (P037IncomingMetric.nativeMetric x d n hn S anchor G hS) (.inr ia) z =
      I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z := by
  change SourcePositiveMetricGram.metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _ =
    SourcePositiveMetricGram.metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _
  exact congrArg (SourcePositiveMetricGram.metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
    (incoming_tensor x d n hn S anchor G hS ia z hz)

theorem outgoing_density (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (P037OutgoingAtlas.nativeAtlas x d n hn S anchor G hS).domain (.inr ia)) :
    I06956.metricDensity (P037OutgoingMetric.nativeMetric x d n hn S anchor G hS) (.inr ia) z =
      I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) ia z := by
  change SourcePositiveMetricGram.metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _ =
    SourcePositiveMetricGram.metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _
  exact congrArg (SourcePositiveMetricGram.metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
    (outgoing_tensor x d n hn S anchor G hS ia z hz)

#print axioms incoming_tensor
#print axioms outgoing_tensor
#print axioms incoming_density
#print axioms outgoing_density
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053TailDensity
end
