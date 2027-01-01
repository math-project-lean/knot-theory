import CylinderMetric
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

def rawEquiv (q : ℕ) (a : ℝ) : (Raw[q]) ≃ₗ[ℝ] (Raw[q]) :=
  (tm).shiftEquiv x d S hS hAb anchor D26 incomingCylinderCharts_cover q γ δ a

local notation "move" => rawEquiv x d n hn S hS hAb anchor G D26 γ δ

theorem raw_read (q : ℕ) (a : ℝ) (s : Raw[q]) (i : IncomingChartIndex × ℝ) (z : NativeE 4) :
    ((move) q a s).val.val i z = Cylinder.shift γ δ a (((rawC) i).symm z).2 •
      s.val.val (relabel a i) z := rfl

theorem raw_cancel (q : ℕ) (a : ℝ) (s : Raw[q]) :
    (move) q a ((move) q (-a) s) = s :=
  (tm).shift_cancel x d S hS hAb anchor D26 incomingCylinderCharts_cover q γ δ a s

theorem raw_sd (a : ℝ) (s : SD) : (move) 2 a s.val ∈ (SD) := by
  intro i z hz
  have hz' : z ∈ (rawA).domain (relabel a i) := by
    have he : ((rawC) (relabel a i)).target = ((rawC) i).target := ((tm).move a).target i
    change z ∈ ((rawC) (relabel a i)).target
    rw [he]
    exact hz
  have h := s.property (relabel a i) z hz'
  change (H₂).star i z (((move) 2 a s.val).val.val i z) = ((move) 2 a s.val).val.val i z
  rw [raw_read, map_smul]
  exact congrArg (fun b : NativeAlternating 4 2 (Col) =>
    Cylinder.shift γ δ a (((rawC) i).symm z).2 • b)
    ((hodge x d n hn S hS hAb anchor G a i z hz (s.val.val.val (relabel a i) z)).trans h)

def sdEquiv (a : ℝ) : (SD) ≃ₗ[ℝ] (SD) where
  toFun s := ⟨(move) 2 a s.val, raw_sd x d n hn S hS hAb anchor G D26 γ δ a s⟩
  invFun s := ⟨(move) 2 (-a) s.val, raw_sd x d n hn S hS hAb anchor G D26 γ δ (-a) s⟩
  left_inv s := by
    apply Subtype.ext
    exact ((move) 2 a).symm_apply_apply s.val
  right_inv s := Subtype.ext (raw_cancel x d n hn S hS hAb anchor G D26 γ δ 2 a s.val)
  map_add' s t := Subtype.ext (map_add ((move) 2 a) s.val t.val)
  map_smul' c s := Subtype.ext (map_smul ((move) 2 a) c s.val)

def rawTargetEquiv (a : ℝ) : (RTarget) ≃ₗ[ℝ] (RTarget) :=
  ((move) 0 a).prodCongr (sdEquiv x d n hn S hS hAb anchor G D26 γ δ a)

theorem raw_target_cancel (a : ℝ) (s : RTarget) :
    rawTargetEquiv x d n hn S hS hAb anchor G D26 γ δ a (rawTargetEquiv x d n hn S hS hAb anchor G D26 γ δ (-a) s) = s := by
  apply Prod.ext
  · exact raw_cancel x d n hn S hS hAb anchor G D26 γ δ 0 a s.1
  · exact Subtype.ext (raw_cancel x d n hn S hS hAb anchor G D26 γ δ 2 a s.2.val)

#print axioms rawEquiv
#print axioms raw_sd
#print axioms sdEquiv
#print axioms raw_target_cancel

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

def rawEquiv (q : ℕ) (a : ℝ) : (Raw[q]) ≃ₗ[ℝ] (Raw[q]) :=
  (tm).shiftEquiv x d S hS hAb anchor D26 (outgoingCylinderCharts_cover x d hn) q γ δ a

local notation "move" => rawEquiv x d n hn S hS hAb anchor G D26 γ δ

theorem raw_read (q : ℕ) (a : ℝ) (s : Raw[q]) (i : OutgoingChartIndex x d n hn × ℝ) (z : NativeE 4) :
    ((move) q a s).val.val i z = Cylinder.shift γ δ a (((rawC) i).symm z).2 •
      s.val.val (relabel a i) z := rfl

theorem raw_cancel (q : ℕ) (a : ℝ) (s : Raw[q]) :
    (move) q a ((move) q (-a) s) = s :=
  (tm).shift_cancel x d S hS hAb anchor D26 (outgoingCylinderCharts_cover x d hn) q γ δ a s

theorem raw_sd (a : ℝ) (s : SD) : (move) 2 a s.val ∈ (SD) := by
  intro i z hz
  have hz' : z ∈ (rawA).domain (relabel a i) := by
    have he : ((rawC) (relabel a i)).target = ((rawC) i).target := ((tm).move a).target i
    change z ∈ ((rawC) (relabel a i)).target
    rw [he]
    exact hz
  have h := s.property (relabel a i) z hz'
  change (H₂).star i z (((move) 2 a s.val).val.val i z) = ((move) 2 a s.val).val.val i z
  rw [raw_read, map_smul]
  exact congrArg (fun b : NativeAlternating 4 2 (Col) =>
    Cylinder.shift γ δ a (((rawC) i).symm z).2 • b)
    ((hodge x d n hn S hS hAb anchor G a i z hz (s.val.val.val (relabel a i) z)).trans h)

def sdEquiv (a : ℝ) : (SD) ≃ₗ[ℝ] (SD) where
  toFun s := ⟨(move) 2 a s.val, raw_sd x d n hn S hS hAb anchor G D26 γ δ a s⟩
  invFun s := ⟨(move) 2 (-a) s.val, raw_sd x d n hn S hS hAb anchor G D26 γ δ (-a) s⟩
  left_inv s := by
    apply Subtype.ext
    exact ((move) 2 a).symm_apply_apply s.val
  right_inv s := Subtype.ext (raw_cancel x d n hn S hS hAb anchor G D26 γ δ 2 a s.val)
  map_add' s t := Subtype.ext (map_add ((move) 2 a) s.val t.val)
  map_smul' c s := Subtype.ext (map_smul ((move) 2 a) c s.val)

def rawTargetEquiv (a : ℝ) : (RTarget) ≃ₗ[ℝ] (RTarget) :=
  ((move) 0 a).prodCongr (sdEquiv x d n hn S hS hAb anchor G D26 γ δ a)

theorem raw_target_cancel (a : ℝ) (s : RTarget) :
    rawTargetEquiv x d n hn S hS hAb anchor G D26 γ δ a (rawTargetEquiv x d n hn S hS hAb anchor G D26 γ δ (-a) s) = s := by
  apply Prod.ext
  · exact raw_cancel x d n hn S hS hAb anchor G D26 γ δ 0 a s.1
  · exact Subtype.ext (raw_cancel x d n hn S hS hAb anchor G D26 γ δ 2 a s.2.val)

#print axioms rawEquiv
#print axioms raw_sd
#print axioms sdEquiv
#print axioms raw_target_cancel

end Outgoing
end Knot036.Atlas
end
