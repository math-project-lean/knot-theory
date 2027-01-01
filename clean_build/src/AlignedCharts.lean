import FastBound
import LocalDifferential
import RawCylinderMotion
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

def shifted (r : ℝ) (i : Ix) : (IncomingChartIndex × ℝ) × Bool :=
  (relabel r i.1.1, i.1.2)

theorem aligned (r : ℝ) (i : Ix) (z : NativeE 4) (hz : z ∈ ((newC) i).target) :
    ∃ j : Ix, j.1 = shifted r i ∧ z ∈ ((newC) j).target := by
  have h : z ∈ (oldA).domain ((i.1.1.1,i.1.1.2),i.1.2) := hz.1
  have h' : z ∈ ((oldC) (shifted r i)).target := by
    have hh := P053E28ProductFrames.incoming_domain_translate i.1.1.1
      i.1.1.2 (i.1.1.2-r) i.1.2
    rw [hh] at h
    exact h
  exact ⟨pointIndex (I₀) (oldC) (shifted r i) z h',rfl,
    pointIndex_target (I₀) (oldC) (act) (az) (aa) (ao) _ z h'⟩

def stamp (i : Ix) (z : NativeE 4) : ℝ :=
  (((rawC) i.1.1).symm ((signEquiv i.1.2).symm z)).2

theorem stamp_shift (r : ℝ) (i j : Ix) (hj : j.1 = shifted r i) (z : NativeE 4) :
    stamp j z = stamp i z + r := by
  unfold stamp
  rw [hj]
  exact congrArg Prod.snd (((incomingTimes 1).move r).proj i.1.1 ((signEquiv i.1.2).symm z))

theorem stamp_weight (i : Ix) (z : NativeE 4) :
    (C).weight.val ((C).atlas.projection i z) =
      P043N01.signedCylinderValue G.gamma δ (-δ) (stamp i z) := by
  have h := P043IncomingCylinderAtlas.projection_original n x d G.gamma G.gamma_pos G.gamma_lt_width.le i z
  have h₁ := congrArg (C).weight.val h
  have h₂ := P043IncomingCylinderChannel.physical_weight x d n hn S hS hAb anchor G D26 δ (-δ)
    (P043PhysicalCylinderProjection.Incoming.projection n (((oldC) i.1).symm z))
  k036_done h₁.trans h₂

#print axioms aligned
#print axioms stamp_shift
#print axioms stamp_weight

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

def shifted (r : ℝ) (i : Ix) : (OutgoingChartIndex x d n hn × ℝ) × Bool :=
  (relabel r i.1.1, i.1.2)

theorem aligned (r : ℝ) (i : Ix) (z : NativeE 4) (hz : z ∈ ((newC) i).target) :
    ∃ j : Ix, j.1 = shifted x d n hn r i ∧ z ∈ ((newC) j).target := by
  have h : z ∈ (oldA).domain ((i.1.1.1,i.1.1.2),i.1.2) := hz.1
  have h' : z ∈ ((oldC) (shifted x d n hn r i)).target := by
    have hh := P053E28ProductFrames.outgoing_domain_translate x d n hn i.1.1.1
      i.1.1.2 (i.1.1.2-r) i.1.2
    rw [hh] at h
    exact h
  exact ⟨pointIndex (I₀) (oldC) (shifted x d n hn r i) z h',rfl,
    pointIndex_target (I₀) (oldC) (act) (az) (aa) (ao) _ z h'⟩

def stamp (i : Ix) (z : NativeE 4) : ℝ :=
  (((rawC) i.1.1).symm ((signEquiv i.1.2).symm z)).2

theorem stamp_shift (r : ℝ) (i j : Ix) (hj : j.1 = shifted x d n hn r i) (z : NativeE 4) :
    stamp x d n hn j z = stamp x d n hn i z + r := by
  unfold stamp
  rw [hj]
  exact congrArg Prod.snd (((tm).move r).proj i.1.1 ((signEquiv i.1.2).symm z))

theorem stamp_weight (i : Ix) (z : NativeE 4) :
    (C).weight.val ((C).atlas.projection i z) =
      P043N01.signedCylinderValue G.gamma δ (-δ) (stamp x d n hn i z) := by
  have h := P043OutgoingCylinderAtlas.projection_original x d n hn S hS anchor G i z
  have h₁ := congrArg (C).weight.val h
  have h₂ := P043OutgoingCylinderChannel.physical_weight x d n hn S hS hAb anchor G D26 δ (-δ)
    (P043PhysicalCylinderProjection.Outgoing.projection x d n (((oldC) i.1).symm z))
  k036_done h₁.trans h₂

#print axioms aligned
#print axioms stamp_shift
#print axioms stamp_weight

end Outgoing
end Knot036.Atlas
end
