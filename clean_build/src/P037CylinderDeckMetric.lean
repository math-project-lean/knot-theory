import P037PieceDeckMetric
import P037FiniteDeckMetric
import P037ActualPhysicalFlat

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037CylinderDeckMetric
open P037GlobalMetric P037DeckMetric P037OriginalFlat P037ActualNative P037MetricGluing
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]

theorem incoming_global_chart (k : ZMod n) (i j) (z : NativeE 4)
    (hz : z ∈ (globalDeckChange SphereTimeModel incomingCylinderChartE4
      (incomingCylinderFiniteDiffeomorph n) k i j).source) (v w : NativeE 4) :
    (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor j
      (globalDeckChange SphereTimeModel incomingCylinderChartE4 (incomingCylinderFiniteDiffeomorph n) k i j z)
      (fderiv ℝ (globalDeckChange SphereTimeModel incomingCylinderChartE4 (incomingCylinderFiniteDiffeomorph n) k i j) z v)
      (fderiv ℝ (globalDeckChange SphereTimeModel incomingCylinderChartE4 (incomingCylinderFiniteDiffeomorph n) k i j) z w) =
      (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor i z v w := by
  exact nativeFinite_chartTensor SphereTimeModel (incomingCylinderPositive n)
    ((GG39bActualDeck.incomingPositive_smooth n).prodMap contMDiff_id)
    (incomingCylinderPositive_period n (NeZero.pos n))
    (fun p : IncomingCylinder => realProductForm (incomingNativeBoundaryTensor x d S hn p.1))
    (incoming_cylinder_generator x d n hn S) incomingCylinderChartE4 k i j z hz v w

section Outgoing
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

theorem outgoing_global_chart (k : ZMod n) (i j) (z : NativeE 4)
    (hz : z ∈ (globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
      (outgoingCylinderFiniteDiffeomorph x d n hn) k i j).source) (v w : NativeE 4) :
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor j
      (globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
        (outgoingCylinderFiniteDiffeomorph x d n hn) k i j z)
      (fderiv ℝ (globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
        (outgoingCylinderFiniteDiffeomorph x d n hn) k i j) z v)
      (fderiv ℝ (globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
        (outgoingCylinderFiniteDiffeomorph x d n hn) k i j) z w) =
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor i z v w := by
  exact nativeFinite_chartTensor OutgoingNativeProductModel (outgoingCylinderPositive x d n hn)
    ((GG39bActualDeck.outgoingPositive_smooth x d n hn).prodMap contMDiff_id)
    (outgoingCylinderPositive_period x d n hn)
    (fun p : OutgoingCylinder x d n => realProductForm (outgoingBoundaryMetric x d n hn B.g p.1))
    (outgoing_cylinder_generator x d n hn S anchor B)
    (outgoingCylinderChartE4 x d n hn) k i j z hz v w
end Outgoing

#print axioms incoming_global_chart
#print axioms outgoing_global_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037CylinderDeckMetric
