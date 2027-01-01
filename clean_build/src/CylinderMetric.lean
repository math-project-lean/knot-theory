import GenuineTimes
import P053N12OriginalCylinderCompletion
import P053N12OriginalCylinderWeight

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037ActualNative P037NativeAtlas P037ProductCalibration
open Geometry.GG41Original Geometry.GG41Product NativeCompactCore
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry

open Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u

open P053E29Cap
open SourceEndpointContracts
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped P053E29Cap
set_option synthInstance.maxHeartbeats 300000
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "Col" => InitialFibre x d S hS hAb anchor

namespace Incoming
local notation "A" => incomingCylinderNativeAtlas
local notation "g" => P037CylinderMetric.incomingCylinder x d n hn S hS
local notation "H₂" => originalHodgeTwo x d S hS hAb anchor hn G .incomingCylinder

theorem metric (a : ℝ) (i : IncomingChartIndex × ℝ)
    (z : NativeE 4) (hz : z ∈ (A).domain i) :
    (g).tensor i z = (g).tensor (relabel a i) z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact P053E28ActualCylinder.incoming_metric_translate x d n hn S hS
    i.1 i.2 (i.2-a) z hz v w

theorem hodge (a : ℝ) (i : IncomingChartIndex × ℝ)
    (z : NativeE 4) (hz : z ∈ (A).domain i)
    (b : NativeAlternating 4 2 (Col)) :
    (H₂).star i z b = (H₂).star (relabel a i) z b := by
  rw [originalHodgeTwo_readback, originalHodgeTwo_readback]
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  change P037Hodge.calibratedHodge e ((g).tensor i z) (incomingCylinderSign i z) b =
    P037Hodge.calibratedHodge e ((g).tensor (relabel a i) z) (incomingCylinderSign i z) b
  rw [metric x d n hn S hS a i z hz]

#print axioms metric
#print axioms hodge
end Incoming
namespace Outgoing
local notation "A" => outgoingCylinderNativeAtlas x d n hn
local notation "g" => P037CylinderMetric.outgoingCylinder x d n hn S anchor G
local notation "H₂" => originalHodgeTwo x d S hS hAb anchor hn G .outgoingCylinder

theorem metric (a : ℝ) (i : OutgoingChartIndex x d n hn × ℝ)
    (z : NativeE 4) (hz : z ∈ (A).domain i) :
    (g).tensor i z = (g).tensor (relabel a i) z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact P053E28ActualCylinder.outgoing_metric_translate x d n hn S anchor G
    i.1 i.2 (i.2-a) z hz v w

theorem hodge (a : ℝ) (i : OutgoingChartIndex x d n hn × ℝ)
    (z : NativeE 4) (hz : z ∈ (A).domain i)
    (b : NativeAlternating 4 2 (Col)) :
    (H₂).star i z b = (H₂).star (relabel a i) z b := by
  rw [originalHodgeTwo_readback, originalHodgeTwo_readback]
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  change P037Hodge.calibratedHodge e ((g).tensor i z) (outgoingCylinderSign x d n hn i z) b =
    P037Hodge.calibratedHodge e ((g).tensor (relabel a i) z) (outgoingCylinderSign x d n hn i z) b
  rw [metric x d n hn S anchor G a i z hz]

#print axioms metric
#print axioms hodge
end Outgoing
end Knot036.Atlas
end
