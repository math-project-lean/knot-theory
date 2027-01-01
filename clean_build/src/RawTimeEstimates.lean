import MovingFields
import MovingMass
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


open MeasureTheory Cylinder
local instance : MeasurableSpace UnitS3 := borel _
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
open scoped RealInnerProductSpace
set_option linter.unusedTactic false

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

local notation "move" => rawEquiv x d n hn S hS hAb anchor G D26 γ δ
local notation "μ₀" => P053E29Cap.nativeMeasure x d S hS anchor hn G .incomingCylinder
local notation "P" => Knot036.Atlas.active x d n hn S hS hAb anchor G D26 .incomingCylinder
local notation "J" => auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G .incomingCylinder
local notation "X" => Carrier x d hn .incomingCylinder

theorem raw_norm (q : ℕ) (t : ℝ) (a : Raw[q]) :
    ((J) q 0).inner ((move) q t a) ((move) q t a) ≤ Real.exp (2*|δ|)^2 * ((J) q 0).inner a a := by
  rw [auxiliaryUnweightedForm_inner_native,auxiliaryUnweightedForm_inner_native]
  exact moving_mass_le (M := X) (μ₀) (fun p : Y => p.2)
    (fun r => ⇑((move) q r)) rawTranslate ((F) q 0) (n:ℝ)⁻¹ γ δ t a (by positivity)
    (measure_time x d n hn S hS anchor G t)
    (fun s => nativePairingField_integrable x d S hS hAb anchor D26 hn G .incomingCylinder q 0 s s)
    (field_nonneg x d n hn S hS hAb anchor G D26 .incomingCylinder q)
    (field_move x d n hn S hS hAb anchor G D26 γ δ q t a a)

theorem raw_uniform_away (q : ℕ) (b : Raw[q]) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ a : Raw[q], (∀ p : Y, (P) q a p → p.2 ≤ B) →
      ((J) q 0).inner ((move) q (k:ℝ) a) b = 0 := by
  have h := moving_overlap_uniform_eventually_zero (M := X) (μ₀) (fun p : Y => p.2)
    (fun r => ⇑((move) q r)) rawTranslate ((F) q 0) ((P) q) (n:ℝ)⁻¹
    (inactive_left x d n hn S hS hAb anchor G D26 .incomingCylinder q)
    (inactive_right x d n hn S hS hAb anchor G D26 .incomingCylinder q)
    (active_bounded x d n hn S hS hAb anchor G D26 .incomingCylinder q (fun p : Y => p.2) continuous_snd)
    (raw_active x d n hn S hS hAb anchor G D26 γ δ q)
    (fun _ _ => rfl) b B
  filter_upwards [h] with k hk
  intro a ha
  rw [auxiliaryUnweightedForm_inner_native]
  exact hk a ha

theorem raw_away (q : ℕ) (a b : Raw[q]) :
    ∀ᶠ k : ℕ in atTop, ((J) q 0).inner ((move) q (k:ℝ) a) b = 0 := by
  obtain ⟨B,h⟩ := active_bounded x d n hn S hS hAb anchor G D26 .incomingCylinder q (fun p : Y => p.2) continuous_snd a
  filter_upwards [raw_uniform_away x d n hn S hS hAb anchor G D26 γ δ q b B] with k hk
  exact hk a (fun p hp => (le_abs_self p.2).trans (h p hp))

#print axioms raw_norm
#print axioms raw_uniform_away
#print axioms raw_away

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

local notation "move" => rawEquiv x d n hn S hS hAb anchor G D26 γ δ
local notation "μ₀" => P053E29Cap.nativeMeasure x d S hS anchor hn G .outgoingCylinder
local notation "P" => Knot036.Atlas.active x d n hn S hS hAb anchor G D26 .outgoingCylinder
local notation "J" => auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G .outgoingCylinder
local notation "X" => Carrier x d hn .outgoingCylinder

theorem raw_norm (q : ℕ) (t : ℝ) (a : Raw[q]) :
    ((J) q 0).inner ((move) q t a) ((move) q t a) ≤ Real.exp (2*|δ|)^2 * ((J) q 0).inner a a := by
  rw [auxiliaryUnweightedForm_inner_native,auxiliaryUnweightedForm_inner_native]
  exact moving_mass_le (M := X) (μ₀) (fun p : Y => p.2)
    (fun r => ⇑((move) q r)) rawTranslate ((F) q 0) (n:ℝ)⁻¹ γ δ t a (by positivity)
    (measure_time x d n hn S hS anchor G t)
    (fun s => nativePairingField_integrable x d S hS hAb anchor D26 hn G .outgoingCylinder q 0 s s)
    (field_nonneg x d n hn S hS hAb anchor G D26 .outgoingCylinder q)
    (field_move x d n hn S hS hAb anchor G D26 γ δ q t a a)

theorem raw_uniform_away (q : ℕ) (b : Raw[q]) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ a : Raw[q], (∀ p : Y, (P) q a p → p.2 ≤ B) →
      ((J) q 0).inner ((move) q (k:ℝ) a) b = 0 := by
  have h := moving_overlap_uniform_eventually_zero (M := X) (μ₀) (fun p : Y => p.2)
    (fun r => ⇑((move) q r)) rawTranslate ((F) q 0) ((P) q) (n:ℝ)⁻¹
    (inactive_left x d n hn S hS hAb anchor G D26 .outgoingCylinder q)
    (inactive_right x d n hn S hS hAb anchor G D26 .outgoingCylinder q)
    (active_bounded x d n hn S hS hAb anchor G D26 .outgoingCylinder q (fun p : Y => p.2) continuous_snd)
    (raw_active x d n hn S hS hAb anchor G D26 γ δ q)
    (fun _ _ => rfl) b B
  filter_upwards [h] with k hk
  intro a ha
  rw [auxiliaryUnweightedForm_inner_native]
  exact hk a ha

theorem raw_away (q : ℕ) (a b : Raw[q]) :
    ∀ᶠ k : ℕ in atTop, ((J) q 0).inner ((move) q (k:ℝ) a) b = 0 := by
  obtain ⟨B,h⟩ := active_bounded x d n hn S hS hAb anchor G D26 .outgoingCylinder q (fun p : Y => p.2) continuous_snd a
  filter_upwards [raw_uniform_away x d n hn S hS hAb anchor G D26 γ δ q b B] with k hk
  exact hk a (fun p hp => (le_abs_self p.2).trans (h p hp))

#print axioms raw_norm
#print axioms raw_uniform_away
#print axioms raw_away

end Outgoing
end Knot036.Atlas
end
