import P037OriginalProductCalibration
import P037OrientedGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration
open P037NativeAtlas
universe u
variable {m : ℕ} [NeZero m] {M ι : Type u} {EM HM : Type*} [TopologicalSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [ChartedSpace HM M] (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (ε : ι → NativeE m → ℝ)

def pointSign (i) (p : (C i).source) : ℝ := ε i (C i p.val)

theorem pointSign_locallyConstant
    (hc : ∀ i z, z ∈ (C i).target → ∀ᶠ w in 𝓝 z, ε i w = ε i z) (i) :
    IsLocallyConstant (pointSign I C ε i) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  have h := hc i _ ((C i).map_source p.property)
  have hf : ContinuousAt (fun q : (C i).source => C i q.val) p :=
    ((C i).toOpenPartialHomeomorph.continuousOn.continuousAt ((C i).open_source.mem_nhds p.property)).comp
      continuous_subtype_val.continuousAt
  exact hf.eventually h

theorem pointSign_calibrated
    (hp : ∀ i j z, z ∈ ((C i).symm.trans (C j)).source →
      0 < ε j (((C i).symm.trans (C j)) z) *
        (fderiv ℝ ((C i).symm.trans (C j)) z).det * ε i z)
    (i j) (p : M) (hi : p ∈ (C i).source) (hj : p ∈ (C j).source) :
    0 < pointSign I C ε i ⟨p,hi⟩ * pointSign I C ε j ⟨p,hj⟩ *
      (fderiv ℝ (overlap I C i j) (C i p)).det := by
  have hl : (C i).symm (C i p) = p := (C i).left_inv hi
  have hz : C i p ∈ ((C i).symm.trans (C j)).source :=
    ⟨(C i).map_source hi,by change (C i).symm (C i p) ∈ (C j).source; rw [hl];exact hj⟩
  have h := hp i j (C i p) hz
  change 0 < ε j (C j ((C i).symm (C i p))) * _ * _ at h
  rw [hl] at h
  change 0 < ε i (C i p) * ε j (C j p) * (fderiv ℝ ((C i).symm.trans (C j)) (C i p)).det
  convert h using 1 <;> ring

def ofCoordinateSigns
    (hs : ∀ i z, z ∈ (C i).target → ε i z ^ 2 = 1)
    (hc : ∀ i z, z ∈ (C i).target → ∀ᶠ w in 𝓝 z, ε i w = ε i z)
    (hp : ∀ i j z, z ∈ ((C i).symm.trans (C j)).source →
      0 < ε j (((C i).symm.trans (C j)) z) *
        (fderiv ℝ ((C i).symm.trans (C j)) z).det * ε i z) :
    P037OrientedGeometry.CalibrationData I C where
  sign := pointSign I C ε
  locally_constant := pointSign_locallyConstant I C ε hc
  square i p := hs i _ ((C i).map_source p.property)
  calibrated := pointSign_calibrated I C ε hp

#print axioms ofCoordinateSigns
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductCalibration
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG41
open P037NativeAtlas P037ActualNative P037Calibration
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]

def outgoingBoundaryData :
    letI := outgoingBoundaryChartedSpace x d n hn
    P037OrientedGeometry.CalibrationData 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact ofCoordinateSigns 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn)
    (outgoingBoundarySign x d n hn)
    (fun i z _ => outgoingBoundary_square x d n hn i z)
    (outgoingBoundary_locallyConstant x d n hn) (outgoingBoundary_positive x d n hn)

def outgoingCylinderData :
    letI := outgoingBoundaryChartedSpace x d n hn
    P037OrientedGeometry.CalibrationData OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact ofCoordinateSigns OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (outgoingCylinderSign x d n hn)
    (fun i z _ => outgoingCylinder_square x d n hn i z)
    (outgoingCylinder_locallyConstant x d n hn) (outgoingCylinder_positive x d n hn)

def incomingBoundaryData :
    P037OrientedGeometry.CalibrationData (𝓡 3) incomingBoundaryChartE3 :=
  ofCoordinateSigns (𝓡 3) incomingBoundaryChartE3 incomingBoundarySign
    (fun i z _ => incomingBoundary_square i z) incomingBoundary_locallyConstant incomingBoundary_positive

def incomingCylinderData :
    P037OrientedGeometry.CalibrationData SphereTimeModel incomingCylinderChartE4 :=
  ofCoordinateSigns SphereTimeModel incomingCylinderChartE4 incomingCylinderSign
    (fun i z _ => incomingCylinder_square i z) incomingCylinder_locallyConstant incomingCylinder_positive

#print axioms outgoingBoundaryData
#print axioms outgoingCylinderData
#print axioms incomingBoundaryData
#print axioms incomingCylinderData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductCalibration
