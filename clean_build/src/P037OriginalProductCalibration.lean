import P037CalibratedChartTransport
import P037ActualCylinderNativeAtlases
import P015IncomingOrientationCompatibility
import P015IncomingOrientationSmooth

/-! The four accepted original boundary/cylinder orientations in their actual
native coordinate presentations. Time is the unchanged raw positive clock. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductCalibration
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG41
open P037NativeAtlas P037ActualNative P037Calibration

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def outgoingBoundaryRaw (i : OutgoingChartIndex x d n hn) :
    PartialDiffeomorph 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) (OutgoingBoundary x d n) BoundaryCoord ∞ := {
  toPartialEquiv := (outgoingFixedBoundaryChart x d n hn i).toPartialEquiv
  open_source := (outgoingFixedBoundaryChart x d n hn i).open_source
  open_target := (outgoingFixedBoundaryChart x d n hn i).open_target
  contMDiffOn_toFun := (outgoingFixedBoundaryChart_native_smooth x d n hn i).1
  contMDiffOn_invFun := (outgoingFixedBoundaryChart_native_smooth x d n hn i).2 }

def incomingBoundaryRaw (i : IncomingChartIndex) :
    PartialDiffeomorph (𝓡 3) 𝓘(ℝ,BoundaryCoord) IncomingBoundary BoundaryCoord ∞ := {
  toPartialEquiv := (incomingFixedBoundaryChart i).toPartialEquiv
  open_source := (incomingFixedBoundaryChart i).open_source
  open_target := (incomingFixedBoundaryChart i).open_target
  contMDiffOn_toFun := (incomingFixedBoundaryChart_native_smooth i).1
  contMDiffOn_invFun := (incomingFixedBoundaryChart_native_smooth i).2 }

def outgoingBoundarySign (i : OutgoingChartIndex x d n hn) (z : NativeE 3) : ℝ :=
  outgoingBoundaryOrientation x d n hn i.val (incomingBoundaryCoordinateEquiv z)

def incomingBoundarySign (i : IncomingChartIndex) (z : NativeE 3) : ℝ :=
  incomingFixedOrientationSign i (incomingBoundaryCoordinateEquiv z)

def outgoingCylinderSign (i : OutgoingChartIndex x d n hn × ℝ) (z : NativeE 4) : ℝ :=
  outgoingCylinderOrientation x d n hn i.1 (originalProductCoordinates z)

def incomingCylinderSign (i : IncomingChartIndex × ℝ) (z : NativeE 4) : ℝ :=
  incomingFixedOrientationSign i.1 (originalProductCoordinates z).1

theorem outgoingBoundary_square (i : OutgoingChartIndex x d n hn) (z : NativeE 3) :
    outgoingBoundarySign x d n hn i z ^ 2 = 1 := outgoingBoundaryOrientation_sq x d n hn i.val _
theorem incomingBoundary_square (i : IncomingChartIndex) (z : NativeE 3) :
    incomingBoundarySign i z ^ 2 = 1 := incomingFixedOrientationSign_sq i _
theorem outgoingCylinder_square (i : OutgoingChartIndex x d n hn × ℝ) (z : NativeE 4) :
    outgoingCylinderSign x d n hn i z ^ 2 = 1 := outgoingCylinderOrientation_sq x d n hn i.1 _
theorem incomingCylinder_square (i : IncomingChartIndex × ℝ) (z : NativeE 4) :
    incomingCylinderSign i z ^ 2 = 1 := incomingFixedOrientationSign_sq i.1 _

theorem outgoingBoundary_positive (i j : OutgoingChartIndex x d n hn) (z : NativeE 3)
    (hz : z ∈ ((outgoingBoundaryChartE3 x d n hn i).symm.trans (outgoingBoundaryChartE3 x d n hn j)).source) :
    let T := (outgoingBoundaryChartE3 x d n hn i).symm.trans (outgoingBoundaryChartE3 x d n hn j)
    0 < outgoingBoundarySign x d n hn j (T z) * (fderiv ℝ T z).det * outgoingBoundarySign x d n hn i z := by
  exact recoordinate_positive 𝓘(ℝ,BoundaryCoord) incomingBoundaryCoordinateEquiv.symm
    (outgoingBoundaryRaw x d n hn i) (outgoingBoundaryRaw x d n hn j)
    (outgoingBoundaryOrientation x d n hn i.val) (outgoingBoundaryOrientation x d n hn j.val)
    (outgoingBoundaryOrientation_transition x d n hn i.val j.val) z hz

theorem incomingBoundary_raw_positive (i j : IncomingChartIndex) (z : BoundaryCoord)
    (hz : z ∈ ((incomingBoundaryRaw i).symm.trans (incomingBoundaryRaw j)).source) :
    let T := (incomingBoundaryRaw i).symm.trans (incomingBoundaryRaw j)
    0 < incomingFixedOrientationSign j (T z) * (fderiv ℝ T z).det * incomingFixedOrientationSign i z := by
  have h := incomingFixedTransition_calibrated_det_positive i j z hz
  dsimp only
  change 0 < incomingFixedOrientationSign j (incomingFixedTransition i j z) *
    (fderiv ℝ (incomingFixedTransition i j) z).toLinearMap.det * incomingFixedOrientationSign i z
  convert h using 1 <;> ring

theorem incomingBoundary_positive (i j : IncomingChartIndex) (z : NativeE 3)
    (hz : z ∈ ((incomingBoundaryChartE3 i).symm.trans (incomingBoundaryChartE3 j)).source) :
    let T := (incomingBoundaryChartE3 i).symm.trans (incomingBoundaryChartE3 j)
    0 < incomingBoundarySign j (T z) * (fderiv ℝ T z).det * incomingBoundarySign i z := by
  exact recoordinate_positive (𝓡 3) incomingBoundaryCoordinateEquiv.symm
    (incomingBoundaryRaw i) (incomingBoundaryRaw j)
    (incomingFixedOrientationSign i) (incomingFixedOrientationSign j)
    (incomingBoundary_raw_positive i j) z hz

theorem outgoingCylinder_positive (i j : OutgoingChartIndex x d n hn × ℝ) (z : NativeE 4)
    (hz : z ∈ ((outgoingCylinderChartE4 x d n hn i).symm.trans (outgoingCylinderChartE4 x d n hn j)).source) :
    let T := (outgoingCylinderChartE4 x d n hn i).symm.trans (outgoingCylinderChartE4 x d n hn j)
    0 < outgoingCylinderSign x d n hn j (T z) * (fderiv ℝ T z).det * outgoingCylinderSign x d n hn i z := by
  exact recoordinate_positive OutgoingNativeProductModel originalProductCoordinates.symm
    (outgoingCylinderChartNativeDiffeomorph x d n hn i.1 i.2)
    (outgoingCylinderChartNativeDiffeomorph x d n hn j.1 j.2)
    (outgoingCylinderOrientation x d n hn i.1) (outgoingCylinderOrientation x d n hn j.1)
    (outgoingCylinderOrientation_transition x d n hn i.1 j.1 i.2 j.2) z hz

theorem incomingCylinder_raw_positive (i j : IncomingChartIndex × ℝ) (z : Geometry.GG41Product.Model)
    (hz : z ∈ ((incomingCylinderChart i.1 i.2).symm.trans (incomingCylinderChart j.1 j.2)).source) :
    let T := (incomingCylinderChart i.1 i.2).symm.trans (incomingCylinderChart j.1 j.2)
    0 < incomingFixedOrientationSign j.1 (T z).1 * (fderiv ℝ T z).det * incomingFixedOrientationSign i.1 z.1 := by
  have hz' : z.1 ∈ incomingFixedOverlap i.1 j.1 := by
    change z ∈ ((chart (incomingFixedBoundaryChart i.1) i.2).symm.trans
      (chart (incomingFixedBoundaryChart j.1) j.2)).source at hz
    rw [chart_transition_source_set] at hz
    exact hz.1
  have h := incomingFixedTransition_calibrated_det_positive i.1 j.1 z.1 hz'
  dsimp only
  change 0 < incomingFixedOrientationSign j.1
    (((chart (incomingFixedBoundaryChart i.1) i.2).symm.trans
      (chart (incomingFixedBoundaryChart j.1) j.2)) z).1 *
    (fderiv ℝ (fun q => ((chart (incomingFixedBoundaryChart i.1) i.2).symm.trans
      (chart (incomingFixedBoundaryChart j.1) j.2)) q) z).toLinearMap.det *
      incomingFixedOrientationSign i.1 z.1
  rw [chart_transition_det (incomingFixedBoundaryChart i.1) (incomingFixedBoundaryChart j.1) i.2 j.2 z (incomingBoundaryChart_transition_smooth i.1.val j.1.val) hz,
    chart_transition_apply]
  change 0 < incomingFixedOrientationSign j.1 (incomingFixedTransition i.1 j.1 z.1) *
    (fderiv ℝ (incomingFixedTransition i.1 j.1) z.1).toLinearMap.det * incomingFixedOrientationSign i.1 z.1
  convert h using 1 <;> ring

theorem incomingCylinder_positive (i j : IncomingChartIndex × ℝ) (z : NativeE 4)
    (hz : z ∈ ((incomingCylinderChartE4 i).symm.trans (incomingCylinderChartE4 j)).source) :
    let T := (incomingCylinderChartE4 i).symm.trans (incomingCylinderChartE4 j)
    0 < incomingCylinderSign j (T z) * (fderiv ℝ T z).det * incomingCylinderSign i z := by
  exact recoordinate_positive SphereTimeModel originalProductCoordinates.symm
    (incomingCylinderChartNativeDiffeomorph i.1 i.2) (incomingCylinderChartNativeDiffeomorph j.1 j.2)
    (fun q => incomingFixedOrientationSign i.1 q.1) (fun q => incomingFixedOrientationSign j.1 q.1)
    (incomingCylinder_raw_positive i j) z hz

theorem outgoingBoundary_locallyConstant (i : OutgoingChartIndex x d n hn) (z : NativeE 3)
    (hz : z ∈ (outgoingBoundaryChartE3 x d n hn i).target) :
    ∀ᶠ w in 𝓝 z, outgoingBoundarySign x d n hn i w = outgoingBoundarySign x d n hn i z := by
  have ht : incomingBoundaryCoordinateEquiv z ∈ (outgoingBoundaryChart x d n hn i.val).target := hz.2
  rw [outgoingBoundaryChart_target] at ht
  exact incomingBoundaryCoordinateEquiv.continuousAt.eventually
    (GC01.actualBoundaryCoordinateCalibration_locallyConstant x d n hn i.val _ ht)

theorem incomingBoundary_locallyConstant (i : IncomingChartIndex) (z : NativeE 3)
    (hz : z ∈ (incomingBoundaryChartE3 i).target) :
    ∀ᶠ w in 𝓝 z, incomingBoundarySign i w = incomingBoundarySign i z := by
  have ht : incomingBoundaryCoordinateEquiv z ∈ (incomingFixedBoundaryChart i).target := hz.2
  exact incomingBoundaryCoordinateEquiv.continuousAt.eventually
    (incomingFixedOrientationSign_locally_constant i _ ht)

theorem outgoingCylinder_locallyConstant (i : OutgoingChartIndex x d n hn × ℝ) (z : NativeE 4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn i).target) :
    ∀ᶠ w in 𝓝 z, outgoingCylinderSign x d n hn i w = outgoingCylinderSign x d n hn i z := by
  have ht : (originalProductCoordinates z).1 ∈ (outgoingBoundaryChart x d n hn i.1.val).target := hz.2.1
  rw [outgoingBoundaryChart_target] at ht
  exact (continuous_fst.comp originalProductCoordinates.continuous).continuousAt.eventually
    (GC01.actualBoundaryCoordinateCalibration_locallyConstant x d n hn i.1.val _ ht)

theorem incomingCylinder_locallyConstant (i : IncomingChartIndex × ℝ) (z : NativeE 4)
    (hz : z ∈ (incomingCylinderChartE4 i).target) :
    ∀ᶠ w in 𝓝 z, incomingCylinderSign i w = incomingCylinderSign i z := by
  have ht : (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart i.1).target := hz.2.1
  exact (continuous_fst.comp originalProductCoordinates.continuous).continuousAt.eventually
    (incomingFixedOrientationSign_locally_constant i.1 _ ht)

#print axioms outgoingBoundary_positive
#print axioms incomingBoundary_positive
#print axioms outgoingCylinder_positive
#print axioms incomingCylinder_positive
#print axioms outgoingBoundary_locallyConstant
#print axioms incomingBoundary_locallyConstant
#print axioms outgoingCylinder_locallyConstant
#print axioms incomingCylinder_locallyConstant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductCalibration
