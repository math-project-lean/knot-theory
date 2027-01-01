import RawCylinderMotion
import ActiveSupport
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 4100000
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


open MeasureTheory
local instance : MeasurableSpace UnitS3 := borel _
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
open Geometry.GG41OutgoingPhysicalMeasure Geometry.GG41IncomingMeasure

private theorem alt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ} (c : ℝ) :
    c • (0 : NativeAlternating 4 q F) = 0 := smul_zero c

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
local notation "ax" => P053E29Cap.atlas x d S hS anchor hn G .incomingCylinder

theorem measure_time (t : ℝ) :
    MeasurePreserving (rawTranslate t) (μ₀) (μ₀) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  exact rawTranslate_measurePreserving (incomingBoundaryMeasure x d S hS hn) t

theorem raw_active (q : ℕ) (t : ℝ) (a : Raw[q]) (p : Y)
    (h : (P) q ((move) q t a) p) : (P) q a (rawTranslate t p) := by
  obtain ⟨i,z,hz,he,hne⟩ := h
  have hz' : z ∈ (rawA).domain (relabel t i) := by
    have he' : ((rawC) (relabel t i)).target = ((rawC) i).target := ((tm).move t).target i
    change z ∈ ((rawC) (relabel t i)).target
    rw [he']
    exact hz
  refine ⟨relabel t i,z,hz',?_,?_⟩
  · exact (((tm).move t).proj i z).trans (congrArg (rawTranslate t) he)
  · intro h0
    apply hne
    rw [raw_read,h0]
    exact alt_zero _

theorem field_move (q : ℕ) (t : ℝ) (a b : Raw[q]) (p : Y) :
    (F) q 0 ((move) q t a) ((move) q t b) p =
      Cylinder.shift γ δ t p.2 ^ 2 * (F) q 0 a b (rawTranslate t p) := by
  have cov := (rawA).covers p
  let i := cov.choose
  let z := cov.choose_spec.choose
  have hz : z ∈ (rawA).domain i := cov.choose_spec.choose_spec.1
  have he : (rawA).projection i z = p := cov.choose_spec.choose_spec.2
  have hz' : z ∈ (rawA).domain (relabel t i) := by
    have he' : ((rawC) (relabel t i)).target = ((rawC) i).target := ((tm).move t).target i
    change z ∈ ((rawC) (relabel t i)).target
    rw [he']
    exact hz
  have hpr : (rawA).projection (relabel t i) z = rawTranslate t p :=
    (((tm).move t).proj i z).trans (congrArg (rawTranslate t) he)
  have h₁ := field_zero_read x d n hn S hS hAb anchor G D26 .incomingCylinder q ((move) q t a) ((move) q t b) i z hz
  have h₂ := field_zero_read x d n hn S hS hAb anchor G D26 .incomingCylinder q a b (relabel t i) z hz'
  have he₁ : (ax).projection i z = p := he
  have he₂ : (ax).projection (relabel t i) z = rawTranslate t p := hpr
  have hx := (congrArg ((F) q 0 ((move) q t a) ((move) q t b)) he₁.symm).trans h₁
  have hy := (congrArg ((F) q 0 a b) he₂.symm).trans h₂
  refine hx.trans (Eq.trans ?_ (congrArg (fun r : ℝ => Cylinder.shift γ δ t p.2 ^ 2 * r) hy.symm))
  have hf := frame_eq (rawA) (gr) i (relabel t i) z (metric x d n hn S hS t i z hz)
  change valuePair ((frame) i z) (((move) q t a).val.val i z) (((move) q t b).val.val i z) =
    Cylinder.shift γ δ t p.2 ^ 2 * valuePair ((frame) (relabel t i) z) (a.val.val (relabel t i) z) (b.val.val (relabel t i) z)
  rw [raw_read,raw_read,hf,valuePair_scale]
  have ht : ((rawC) i).symm z = p := he
  rw [ht]

#print axioms measure_time
#print axioms raw_active
#print axioms field_move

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
local notation "ax" => P053E29Cap.atlas x d S hS anchor hn G .outgoingCylinder

theorem measure_time (t : ℝ) :
    MeasurePreserving (rawTranslate t) (μ₀) (μ₀) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor G
  exact rawTranslate_measurePreserving (sameOutgoingBoundaryMeasure x d n S hn anchor G) t

theorem raw_active (q : ℕ) (t : ℝ) (a : Raw[q]) (p : Y)
    (h : (P) q ((move) q t a) p) : (P) q a (rawTranslate t p) := by
  obtain ⟨i,z,hz,he,hne⟩ := h
  have hz' : z ∈ (rawA).domain (relabel t i) := by
    have he' : ((rawC) (relabel t i)).target = ((rawC) i).target := ((tm).move t).target i
    change z ∈ ((rawC) (relabel t i)).target
    rw [he']
    exact hz
  refine ⟨relabel t i,z,hz',?_,?_⟩
  · exact (((tm).move t).proj i z).trans (congrArg (rawTranslate t) he)
  · intro h0
    apply hne
    rw [raw_read,h0]
    exact alt_zero _

theorem field_move (q : ℕ) (t : ℝ) (a b : Raw[q]) (p : Y) :
    (F) q 0 ((move) q t a) ((move) q t b) p =
      Cylinder.shift γ δ t p.2 ^ 2 * (F) q 0 a b (rawTranslate t p) := by
  have cov := (rawA).covers p
  let i := cov.choose
  let z := cov.choose_spec.choose
  have hz : z ∈ (rawA).domain i := cov.choose_spec.choose_spec.1
  have he : (rawA).projection i z = p := cov.choose_spec.choose_spec.2
  have hz' : z ∈ (rawA).domain (relabel t i) := by
    have he' : ((rawC) (relabel t i)).target = ((rawC) i).target := ((tm).move t).target i
    change z ∈ ((rawC) (relabel t i)).target
    rw [he']
    exact hz
  have hpr : (rawA).projection (relabel t i) z = rawTranslate t p :=
    (((tm).move t).proj i z).trans (congrArg (rawTranslate t) he)
  have h₁ := field_zero_read x d n hn S hS hAb anchor G D26 .outgoingCylinder q ((move) q t a) ((move) q t b) i z hz
  have h₂ := field_zero_read x d n hn S hS hAb anchor G D26 .outgoingCylinder q a b (relabel t i) z hz'
  have he₁ : (ax).projection i z = p := he
  have he₂ : (ax).projection (relabel t i) z = rawTranslate t p := hpr
  have hx := (congrArg ((F) q 0 ((move) q t a) ((move) q t b)) he₁.symm).trans h₁
  have hy := (congrArg ((F) q 0 a b) he₂.symm).trans h₂
  refine hx.trans (Eq.trans ?_ (congrArg (fun r : ℝ => Cylinder.shift γ δ t p.2 ^ 2 * r) hy.symm))
  have hf := frame_eq (rawA) (gr) i (relabel t i) z (metric x d n hn S anchor G t i z hz)
  change valuePair ((frame) i z) (((move) q t a).val.val i z) (((move) q t b).val.val i z) =
    Cylinder.shift γ δ t p.2 ^ 2 * valuePair ((frame) (relabel t i) z) (a.val.val (relabel t i) z) (b.val.val (relabel t i) z)
  rw [raw_read,raw_read,hf,valuePair_scale]
  have ht : ((rawC) i).symm z = p := he
  rw [ht]

#print axioms measure_time
#print axioms raw_active
#print axioms field_move

end Outgoing
end Knot036.Atlas
end
