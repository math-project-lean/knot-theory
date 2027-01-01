import P053E29OriginalPhysicalCylinderProjection
import P053E29OriginalIncomingActionOrbitTypes
import P053E29OriginalOutgoingPhysicalOrbitTypes
/-! Full fixed-axis and free regular orbit readbacks on the two literal
original native cylinder boundaries, with the raw real clock unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderProjection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P037IncomingDeckOrientation P037GlobalCalibration
open Geometry.GG41Original Geometry.GG41Product

namespace Incoming
variable (n : ℕ) [NeZero n]

theorem boundary_action_value (k : ZMod n) (y : IncomingBoundary) :
    (incomingBoundaryAction n k y).val=originalLinearAction n k y.val := by
  have h : Semiconj (Subtype.val : IncomingBoundary→E4) (incomingBoundaryPositive n)
      (incomingMetricRotationIsometry (deckCircle n 1)) := fun _ => rfl
  change (nativeIterateHomeomorph (incomingBoundaryPositive n) k.val y).val=
    linearIterate (incomingMetricRotationIsometry (deckCircle n 1)).toContinuousLinearEquiv
      k.val y.val
  rw [nativeIterateHomeomorph_apply,linearIterate_value]
  exact h.iterate_right k.val y

theorem boundary_orbit_type (y : IncomingBoundary) :
    (∀k : ZMod n,incomingBoundaryAction n k y=y) ∨
      Injective (fun k : ZMod n => incomingBoundaryAction n k y) := by
  rcases P043IncomingActionOrbitTypes.orbit_type n y.val with h|h
  · left
    intro k
    apply Subtype.ext
    exact (boundary_action_value n k y).trans (h k)
  · right
    intro k l he
    apply h
    exact (boundary_action_value n k y).symm.trans
      ((congrArg Subtype.val he).trans (boundary_action_value n l y))

theorem orbit_type (p : IncomingCylinder) :
    (∀k : ZMod n,incomingCylinderFiniteDiffeomorph n k p=p) ∨
      Injective (fun k : ZMod n => incomingCylinderFiniteDiffeomorph n k p) := by
  rcases boundary_orbit_type n p.1 with h|h
  · left
    intro k
    rw [incomingCylinder_action,h]
  · right
    intro k l he
    change incomingCylinderFiniteDiffeomorph n k p=incomingCylinderFiniteDiffeomorph n l p at he
    rw [incomingCylinder_action,incomingCylinder_action] at he
    exact h (congrArg Prod.fst he)
end Incoming

namespace Outgoing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

theorem boundary_orbit_type (y : OutgoingBoundary x d n) :
    (∀k : ZMod n,outgoingBoundaryAction n x d hn k y=y) ∨
      Injective (fun k : ZMod n => outgoingBoundaryAction n x d hn k y) := by
  have he (k : ZMod n) : outgoingBoundaryAction n x d hn k y=
      (Geometry.GG25Canonical.originalFullBoundaryDeck x d n hn)^[k.val] y := by
    change nativeIterateHomeomorph (outgoingBoundaryPositive x d n hn) k.val y=_
    rw [nativeIterateHomeomorph_apply]
    rfl
  simpa only [he] using P043OutgoingPhysical.boundary_orbit_type x d n hn y

theorem orbit_type (p : OutgoingCylinder x d n) :
    (∀k : ZMod n,outgoingCylinderFiniteDiffeomorph x d n hn k p=p) ∨
      Injective (fun k : ZMod n => outgoingCylinderFiniteDiffeomorph x d n hn k p) := by
  rcases boundary_orbit_type x d n hn p.1 with h|h
  · left
    intro k
    rw [outgoingCylinder_action,h]
  · right
    intro k l he
    change outgoingCylinderFiniteDiffeomorph x d n hn k p=
      outgoingCylinderFiniteDiffeomorph x d n hn l p at he
    rw [outgoingCylinder_action,outgoingCylinder_action] at he
    exact h (congrArg Prod.fst he)
end Outgoing

#print axioms Incoming.orbit_type
#print axioms Outgoing.orbit_type
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderProjection
