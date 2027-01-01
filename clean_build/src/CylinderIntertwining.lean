import AlignedStep
import AlignedCore
import NativeSlots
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

open P053N12OriginalChannelDifferential
open scoped RealInnerProductSpace InnerProductSpace

open Knot036.Excision.Piece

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

local notation "BLaw" => NativeAdjointLaws (C).atlas (C).atlasLaws (C).colour (C).adjoint

theorem read_intertwines (BL : BLaw) (r : ℝ) (a : Raw[1]) (b : RTarget)
    (hb : nativeCore (C) BL ((L) a) = (K) b)
    (i : Ix) (z : NativeE 4) (hi : z ∈ ((newC) i).target) :
    (nativeCore (C) BL ((L) ((U) 1 r a))).1.val i z Fin.elim0 = ((K) ((V) r b)).1.val i z Fin.elim0 ∧
    (nativeCore (C) BL ((L) ((U) 1 r a))).2.val.val i z = ((K) ((V) r b)).2.val.val i z := by
  have hA := aligned n r i z hi
  let j := hA.choose
  have hj := hA.choose_spec.1
  have hjz := hA.choose_spec.2
  have hw := core_weighted x d n hn S hS hAb anchor G D26 δ a r i j hj z hi hjz
  have h := step_read x d n hn S hS hAb anchor G D26 δ BL ((L) ((U) 1 r a)) ((L) a) r i j hj z hi hjz hw
  have ht := target_value x d n hn S hS hAb anchor G D26 δ b r i j hj z hi hjz
  have e₀ := congrArg (fun t : (C).TargetCore => Cylinder.shift G.gamma δ r (stamp i z) •
      t.1.val j z Fin.elim0) hb
  have e₂ := congrArg (fun t : (C).TargetCore => Cylinder.shift G.gamma δ r (stamp i z) •
      t.2.val.val j z) hb
  k036_done And.intro (h.1.trans (e₀.trans ht.1.symm)) (h.2.trans (e₂.trans ht.2.symm))

theorem core_intertwines (BL : BLaw) (r : ℝ) (a : Raw[1]) :
    nativeCore (C) BL ((L) ((U) 1 r a)) =
      (K) ((V) r ((K).symm (nativeCore (C) BL ((L) a)))) := by
  k036_bind (NativeGraph.target_slots (C) (K) (V) r) from_slots
    [nativeCore (C) BL ((L) ((U) 1 r a)),nativeCore (C) BL ((L) a),read_intertwines x d n hn S hS hAb anchor G D26 δ BL r a]

#print axioms read_intertwines
#print axioms core_intertwines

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

local notation "BLaw" => NativeAdjointLaws (C).atlas (C).atlasLaws (C).colour (C).adjoint

theorem read_intertwines (BL : BLaw) (r : ℝ) (a : Raw[1]) (b : RTarget)
    (hb : nativeCore (C) BL ((L) a) = (K) b)
    (i : Ix) (z : NativeE 4) (hi : z ∈ ((newC) i).target) :
    (nativeCore (C) BL ((L) ((U) 1 r a))).1.val i z Fin.elim0 = ((K) ((V) r b)).1.val i z Fin.elim0 ∧
    (nativeCore (C) BL ((L) ((U) 1 r a))).2.val.val i z = ((K) ((V) r b)).2.val.val i z := by
  have hA := aligned x d n hn r i z hi
  let j := hA.choose
  have hj := hA.choose_spec.1
  have hjz := hA.choose_spec.2
  have hw := core_weighted x d n hn S hS hAb anchor G D26 δ a r i j hj z hi hjz
  have h := step_read x d n hn S hS hAb anchor G D26 δ BL ((L) ((U) 1 r a)) ((L) a) r i j hj z hi hjz hw
  have ht := target_value x d n hn S hS hAb anchor G D26 δ b r i j hj z hi hjz
  have e₀ := congrArg (fun t : (C).TargetCore => Cylinder.shift G.gamma δ r (stamp x d n hn i z) •
      t.1.val j z Fin.elim0) hb
  have e₂ := congrArg (fun t : (C).TargetCore => Cylinder.shift G.gamma δ r (stamp x d n hn i z) •
      t.2.val.val j z) hb
  k036_done And.intro (h.1.trans (e₀.trans ht.1.symm)) (h.2.trans (e₂.trans ht.2.symm))

theorem core_intertwines (BL : BLaw) (r : ℝ) (a : Raw[1]) :
    nativeCore (C) BL ((L) ((U) 1 r a)) =
      (K) ((V) r ((K).symm (nativeCore (C) BL ((L) a)))) := by
  k036_bind (NativeGraph.target_slots (C) (K) (V) r) from_slots
    [nativeCore (C) BL ((L) ((U) 1 r a)),nativeCore (C) BL ((L) a),read_intertwines x d n hn S hS hAb anchor G D26 δ BL r a]

#print axioms read_intertwines
#print axioms core_intertwines

end Outgoing
end Knot036.Atlas
end
