import AlignedCharts
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set
open Function
open Filter
open Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat
open P037ActualNative
open P037NativeAtlas
open P037ProductCalibration
open Geometry.GG41Original
open Geometry.GG41Product
open NativeCompactCore
open KnotHolonomy.ContractRevision20261109
open SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013
open FloerObjects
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


open P036OriginalTargetDensity
open P043NativeChannelCores
open P037OrientedCharts
open P043RotationRestrictedCore
open SourceCapFilledHausdorff
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

namespace Incoming
local notation "rawA" => incomingCylinderNativeAtlas
local notation "rawC" => incomingCylinderChartE4
local notation "gr" => P037CylinderMetric.incomingCylinder x d n hn S hS
local notation "H₂" => originalHodgeTwo x d S hS hAb anchor hn G .incomingCylinder
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
local notation "SD" => signedSelfDual x d S hS hAb anchor D26 hn G .incomingCylinder H₂
local notation "RTarget" => GenuineCore x d S hS hAb anchor D26 hn G .incomingCylinder H₂
local notation "tm" => incomingTimes n
local notation "frame" => Geometry.GG37.nativeMetricFrame (rawA) (gr)
local notation "F" => nativePairingField x d S hS hAb anchor D26 hn G .incomingCylinder
local notation "Y" => IncomingCylinder
variable (γ δ : ℝ)

local notation "I₀" => SphereTimeModel
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "oldA" => P037ProductOriented.incomingCylinderAtlas
local notation "newC" => P043IncomingCylinderAtlas.charts n
local notation "Ix" => P043IncomingCylinderAtlas.ChartIndex
local notation "act" => incomingCylinderFiniteDiffeomorph n
local notation "az" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "aa" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ao" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "L" => P053N12OriginalCylinderGenuineCore.Incoming.sourceEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "K" => P053N12OriginalCylinderGenuineCore.Incoming.targetEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "U" => rawEquiv x d n hn S hS hAb anchor G D26 G.gamma δ
local notation "V" => rawTargetEquiv x d n hn S hS hAb anchor G D26 G.gamma δ
local notation "E" => P053N12OriginalCylinderCoreEquiv.Incoming.equivalence x d n hn S hS hAb anchor G D26

local notation "angle" i => (show NativeE 4 ≃L[ℝ] NativeE 4 from (signEquiv i).symm)

theorem value_read (q : ℕ) (a : Raw[q]) (i : Ix) (z : NativeE 4) (hi : z ∈ ((newC) i).target) :
    ((E) q a).val i z =
      (a.val.val i.1.1 ((angle i.1.2) z)).compContinuousLinearMap (angle i.1.2).toContinuousLinearMap := by
  refine (P053N12OriginalCylinderCoreEquiv.Incoming.forward_value x d n hn S hS hAb anchor G D26 q a i z hi).trans ?_
  have h : z ∈ ((oldC) i.1).target := hi.1
  change P053RefinedCore.refineField x d S hS hAb anchor (I₀) (rawC) incomingCylinderCharts_cover incomingCylinderData q a.val i.1 z = _
  unfold P053RefinedCore.refineField
  exact ite_eq_left h

theorem value_shift (q : ℕ) (r : ℝ) (a : Raw[q]) (i j : Ix)
    (hj : j.1 = shifted r i) (z : NativeE 4)
    (hi : z ∈ ((newC) i).target) (hjz : z ∈ ((newC) j).target) :
    ((E) q ((U) q r a)).val i z =
      Cylinder.shift G.gamma δ r (stamp i z) • ((E) q a).val j z := by
  have h₁ := value_read x d n hn S hS hAb anchor G D26 q ((U) q r a) i z hi
  have h₂ := value_read x d n hn S hS hAb anchor G D26 q a j z hjz
  have h₃ := congrArg (fun p : (IncomingChartIndex × ℝ) × Bool =>
     show NativeAlternating 4 q (Col) from (a.val.val p.1 ((angle p.2) z)).compContinuousLinearMap (angle p.2).toContinuousLinearMap) hj
  have h₄ := congrArg (fun t : NativeAlternating 4 q (Col) =>
    Cylinder.shift G.gamma δ r (stamp i z) • t) (h₂.trans h₃).symm
  k036_done h₁.trans h₄

theorem ordered_shift (q : ℕ) (r : ℝ) (a : Raw[q]) (i j : Ix)
    (hj : j.1 = shifted r i) (z : NativeE 4)
    (hi : z ∈ ((newC) i).target) (hjz : z ∈ ((newC) j).target) :
    (((E) q ((U) q r a)).val i z).toContinuousMultilinearMap =
      Cylinder.shift G.gamma δ r (stamp i z) • (((E) q a).val j z).toContinuousMultilinearMap := by
  exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap
    (value_shift x d n hn S hS hAb anchor G D26 δ q r a i j hj z hi hjz)

#print axioms value_read
#print axioms value_shift
#print axioms ordered_shift

end Incoming
namespace Outgoing
local notation "rawA" => outgoingCylinderNativeAtlas x d n hn
local notation "rawC" => outgoingCylinderChartE4 x d n hn
local notation "gr" => P037CylinderMetric.outgoingCylinder x d n hn S anchor G
local notation "H₂" => originalHodgeTwo x d S hS hAb anchor hn G .outgoingCylinder
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
local notation "SD" => signedSelfDual x d S hS hAb anchor D26 hn G .outgoingCylinder H₂
local notation "RTarget" => GenuineCore x d S hS hAb anchor D26 hn G .outgoingCylinder H₂
local notation "tm" => outgoingTimes x d n hn
local notation "frame" => Geometry.GG37.nativeMetricFrame (rawA) (gr)
local notation "F" => nativePairingField x d S hS hAb anchor D26 hn G .outgoingCylinder
local notation "Y" => OutgoingCylinder x d n
variable (γ δ : ℝ)

local notation "I₀" => OutgoingNativeProductModel
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "oldA" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "Ix" => P043OutgoingCylinderAtlas.ChartIndex x d n hn
local notation "act" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "az" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "aa" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ao" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "L" => P053N12OriginalCylinderGenuineCore.Outgoing.sourceEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "K" => P053N12OriginalCylinderGenuineCore.Outgoing.targetEquivalence x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "U" => rawEquiv x d n hn S hS hAb anchor G D26 G.gamma δ
local notation "V" => rawTargetEquiv x d n hn S hS hAb anchor G D26 G.gamma δ
local notation "E" => P053N12OriginalCylinderCoreEquiv.Outgoing.equivalence x d n hn S hS hAb anchor G D26

local notation "angle" i => (show NativeE 4 ≃L[ℝ] NativeE 4 from (signEquiv i).symm)

theorem value_read (q : ℕ) (a : Raw[q]) (i : Ix) (z : NativeE 4) (hi : z ∈ ((newC) i).target) :
    ((E) q a).val i z =
      (a.val.val i.1.1 ((angle i.1.2) z)).compContinuousLinearMap (angle i.1.2).toContinuousLinearMap := by
  refine (P053N12OriginalCylinderCoreEquiv.Outgoing.forward_value x d n hn S hS hAb anchor G D26 q a i z hi).trans ?_
  have h : z ∈ ((oldC) i.1).target := hi.1
  change P053RefinedCore.refineField x d S hS hAb anchor (I₀) (rawC) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) q a.val i.1 z = _
  unfold P053RefinedCore.refineField
  exact ite_eq_left h

theorem value_shift (q : ℕ) (r : ℝ) (a : Raw[q]) (i j : Ix)
    (hj : j.1 = shifted x d n hn r i) (z : NativeE 4)
    (hi : z ∈ ((newC) i).target) (hjz : z ∈ ((newC) j).target) :
    ((E) q ((U) q r a)).val i z =
      Cylinder.shift G.gamma δ r (stamp x d n hn i z) • ((E) q a).val j z := by
  have h₁ := value_read x d n hn S hS hAb anchor G D26 q ((U) q r a) i z hi
  have h₂ := value_read x d n hn S hS hAb anchor G D26 q a j z hjz
  have h₃ := congrArg (fun p : (OutgoingChartIndex x d n hn × ℝ) × Bool =>
     show NativeAlternating 4 q (Col) from (a.val.val p.1 ((angle p.2) z)).compContinuousLinearMap (angle p.2).toContinuousLinearMap) hj
  have h₄ := congrArg (fun t : NativeAlternating 4 q (Col) =>
    Cylinder.shift G.gamma δ r (stamp x d n hn i z) • t) (h₂.trans h₃).symm
  k036_done h₁.trans h₄

theorem ordered_shift (q : ℕ) (r : ℝ) (a : Raw[q]) (i j : Ix)
    (hj : j.1 = shifted x d n hn r i) (z : NativeE 4)
    (hi : z ∈ ((newC) i).target) (hjz : z ∈ ((newC) j).target) :
    (((E) q ((U) q r a)).val i z).toContinuousMultilinearMap =
      Cylinder.shift G.gamma δ r (stamp x d n hn i z) • (((E) q a).val j z).toContinuousMultilinearMap := by
  exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap
    (value_shift x d n hn S hS hAb anchor G D26 δ q r a i j hj z hi hjz)

#print axioms value_read
#print axioms value_shift
#print axioms ordered_shift

end Outgoing
end Knot036.Atlas
end
