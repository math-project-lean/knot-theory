import P053N12OriginalCylinderSupport
import AlignedCharts
import RawTargetEstimates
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

local notation "Raws" => P053N12OriginalCylinderSupport.Incoming.rawSupported x d n hn S hS hAb anchor G D26
local notation "Qts" => P053N12OriginalCylinderSupport.Incoming.quotientSupported x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "supp" => P053N12OriginalCylinderSupport.Incoming.supported_iff x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "Base" => P053E29Cap.PhysicalCarrier x d .incomingCylinder
local notation "P" => active x d n hn S hS hAb anchor G D26 .incomingCylinder

theorem source_far (a : Raw[1]) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ (i : Ix) (z : NativeE 4), z ∈ ((newC) i).target →
      stamp i z ≤ B → ((L) ((U) 1 (-(k:ℝ)) a)).val i z = 0 := by
  let Z : Set (Base) := {p | B < p.2}
  filter_upwards [(tm).escape x d S hS hAb anchor D26 incomingCylinderCharts_cover 1 G.gamma δ a B] with k hk
  let a' := (U) 1 (-(k:ℝ)) a
  have hs : (Raws) Z 1 a' := by
    intro i z hz hp
    exact hk i z hz (le_of_not_gt hp)
  have ht := ((supp) Z 1 a').mp hs
  intro i z hi ht'
  have he : (C).atlas.projection i z ∉ Z := not_lt.mpr ht'
  have h₁ := ht i z hi he
  k036_done congrArg ContinuousAlternatingMap.toContinuousMultilinearMap h₁

include δ in
theorem raw_below (q : ℕ) (a : Raw[q]) (B : ℝ)
    (h : ∀ (i : Ix) (z : NativeE 4), z ∈ ((newC) i).target → B < stamp i z →
      ((E) q a).val i z = 0) :
    ∀ p : Y, (P) q a p → p.2 ≤ B := by
  let Z : Set (Base) := {p | p.2 ≤ B}
  have hs : (Qts) Z q ((E) q a) := by
    intro i z hz hp
    exact h i z hz (lt_of_not_ge hp)
  have he := ((supp) Z q a).mpr hs
  intro p hp
  obtain ⟨i,z,hz,hp,hne⟩ := hp
  subst p
  by_contra h₀
  exact hne (he i z hz h₀)

#print axioms source_far
#print axioms raw_below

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

local notation "Raws" => P053N12OriginalCylinderSupport.Outgoing.rawSupported x d n hn S hS hAb anchor G D26
local notation "Qts" => P053N12OriginalCylinderSupport.Outgoing.quotientSupported x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "supp" => P053N12OriginalCylinderSupport.Outgoing.supported_iff x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "Base" => P053E29Cap.PhysicalCarrier x d .outgoingCylinder
local notation "P" => active x d n hn S hS hAb anchor G D26 .outgoingCylinder

theorem source_far (a : Raw[1]) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ (i : Ix) (z : NativeE 4), z ∈ ((newC) i).target →
      stamp x d n hn i z ≤ B → ((L) ((U) 1 (-(k:ℝ)) a)).val i z = 0 := by
  let Z : Set (Base) := {p | B < p.2}
  filter_upwards [(tm).escape x d S hS hAb anchor D26 (outgoingCylinderCharts_cover x d hn) 1 G.gamma δ a B] with k hk
  let a' := (U) 1 (-(k:ℝ)) a
  have hs : (Raws) Z 1 a' := by
    intro i z hz hp
    exact hk i z hz (le_of_not_gt hp)
  have ht := ((supp) Z 1 a').mp hs
  intro i z hi ht'
  have he : (C).atlas.projection i z ∉ Z := not_lt.mpr ht'
  have h₁ := ht i z hi he
  k036_done congrArg ContinuousAlternatingMap.toContinuousMultilinearMap h₁

include δ in
theorem raw_below (q : ℕ) (a : Raw[q]) (B : ℝ)
    (h : ∀ (i : Ix) (z : NativeE 4), z ∈ ((newC) i).target → B < stamp x d n hn i z →
      ((E) q a).val i z = 0) :
    ∀ p : Y, (P) q a p → p.2 ≤ B := by
  let Z : Set (Base) := {p | p.2 ≤ B}
  have hs : (Qts) Z q ((E) q a) := by
    intro i z hz hp
    exact h i z hz (lt_of_not_ge hp)
  have he := ((supp) Z q a).mpr hs
  intro p hp
  obtain ⟨i,z,hz,hp,hne⟩ := hp
  subst p
  by_contra h₀
  exact hne (he i z hz h₀)

#print axioms source_far
#print axioms raw_below

end Outgoing
end Knot036.Atlas
end
