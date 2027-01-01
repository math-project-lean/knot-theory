import RawTimeEstimates
import FastBound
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

local notation "J" => auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G .incomingCylinder
local notation "move" => rawEquiv x d n hn S hS hAb anchor G D26 γ δ
local notation "RT" => rawTargetEquiv x d n hn S hS hAb anchor G D26 γ δ
local notation "P" => Knot036.Atlas.active x d n hn S hS hAb anchor G D26 .incomingCylinder

def tpair (a b : RTarget) : ℝ :=
  ((J) 0 0).inner a.1 b.1 + ((J) 2 0).inner a.2.val b.2.val
local notation "N" => tpair x d n hn S hS hAb anchor G D26

def below (B : ℝ) (a : RTarget) : Prop :=
  (∀ p : Y, (P) 0 a.1 p → p.2 ≤ B) ∧ (∀ p : Y, (P) 2 a.2.val p → p.2 ≤ B)

theorem raw_target_norm (t : ℝ) (a : RTarget) :
    (N) ((RT) t a) ((RT) t a) ≤ Real.exp (2*|δ|)^2 * (N) a a := by
  have h₁ := raw_norm x d n hn S hS hAb anchor G D26 γ δ 0 t a.1
  have h₂ := raw_norm x d n hn S hS hAb anchor G D26 γ δ 2 t a.2.val
  k036_done (add_le_add h₁ h₂).trans_eq (mul_add _ _ _).symm

theorem raw_target_away (a b : RTarget) :
    ∀ᶠ k : ℕ in atTop, (N) ((RT) (k:ℝ) a) b = 0 := by
  filter_upwards [raw_away x d n hn S hS hAb anchor G D26 γ δ 0 a.1 b.1, raw_away x d n hn S hS hAb anchor G D26 γ δ 2 a.2.val b.2.val] with k hk hl
  exact (congrArg₂ (fun j k : ℝ => j+k) hk hl).trans (zero_add _)

theorem raw_target_uniform_away (b : RTarget) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ a : RTarget, below x d n hn S hS hAb anchor G D26 B a → (N) ((RT) (k:ℝ) a) b = 0 := by
  filter_upwards [raw_uniform_away x d n hn S hS hAb anchor G D26 γ δ 0 b.1 B,raw_uniform_away x d n hn S hS hAb anchor G D26 γ δ 2 b.2.val B] with k hk hl
  intro a h
  have h₁ := hk a.1 h.1
  have h₂ := hl a.2.val h.2
  exact (congrArg₂ (fun j k : ℝ => j+k) h₁ h₂).trans (zero_add _)

#print axioms raw_target_norm
#print axioms raw_target_away
#print axioms raw_target_uniform_away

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

local notation "J" => auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G .outgoingCylinder
local notation "move" => rawEquiv x d n hn S hS hAb anchor G D26 γ δ
local notation "RT" => rawTargetEquiv x d n hn S hS hAb anchor G D26 γ δ
local notation "P" => Knot036.Atlas.active x d n hn S hS hAb anchor G D26 .outgoingCylinder

def tpair (a b : RTarget) : ℝ :=
  ((J) 0 0).inner a.1 b.1 + ((J) 2 0).inner a.2.val b.2.val
local notation "N" => tpair x d n hn S hS hAb anchor G D26

def below (B : ℝ) (a : RTarget) : Prop :=
  (∀ p : Y, (P) 0 a.1 p → p.2 ≤ B) ∧ (∀ p : Y, (P) 2 a.2.val p → p.2 ≤ B)

theorem raw_target_norm (t : ℝ) (a : RTarget) :
    (N) ((RT) t a) ((RT) t a) ≤ Real.exp (2*|δ|)^2 * (N) a a := by
  have h₁ := raw_norm x d n hn S hS hAb anchor G D26 γ δ 0 t a.1
  have h₂ := raw_norm x d n hn S hS hAb anchor G D26 γ δ 2 t a.2.val
  k036_done (add_le_add h₁ h₂).trans_eq (mul_add _ _ _).symm

theorem raw_target_away (a b : RTarget) :
    ∀ᶠ k : ℕ in atTop, (N) ((RT) (k:ℝ) a) b = 0 := by
  filter_upwards [raw_away x d n hn S hS hAb anchor G D26 γ δ 0 a.1 b.1, raw_away x d n hn S hS hAb anchor G D26 γ δ 2 a.2.val b.2.val] with k hk hl
  exact (congrArg₂ (fun j k : ℝ => j+k) hk hl).trans (zero_add _)

theorem raw_target_uniform_away (b : RTarget) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ a : RTarget, below x d n hn S hS hAb anchor G D26 B a → (N) ((RT) (k:ℝ) a) b = 0 := by
  filter_upwards [raw_uniform_away x d n hn S hS hAb anchor G D26 γ δ 0 b.1 B,raw_uniform_away x d n hn S hS hAb anchor G D26 γ δ 2 b.2.val B] with k hk hl
  intro a h
  have h₁ := hk a.1 h.1
  have h₂ := hl a.2.val h.2
  exact (congrArg₂ (fun j k : ℝ => j+k) h₁ h₂).trans (zero_add _)

#print axioms raw_target_norm
#print axioms raw_target_away
#print axioms raw_target_uniform_away

end Outgoing
end Knot036.Atlas
end
