import SC25CalibrationForm

/-! The original signed top coefficient of a genuine chart-cut form is
positive at its center. The sign is the actual GC01/SC09 calibration. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
open Set Function Manifold Topology Filter MeasureTheory
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SC01 SC09

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local instance : T2Space Fc := capFilled_t2Space x d n
local instance : ∀ k, AddCommGroup (OmegaF x d n hn k : Type) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (OmegaF x d n hn k : Type) := filledMods x d n hn

include hn in
theorem interior_chart_target_nhds (p : Fc) (hp : p ∉ GC01.actualBoundary x d n hn) :
    letI := capFilledChartedSpace x d n hn
    (extChartAt IF p).target ∈ 𝓝 (extChartAt IF p p) := by
  letI := capFilledChartedSpace x d n hn
  have hps : p ∈ (chartAt (EuclideanHalfSpace 4) p).source := mem_chart_source _ p
  have hi : extChartAt IF p p ∈ interior (range IF) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact (GC01.actualChart_interior_iff_normal_positive x d n hn p p hps).mp hp
  exact mem_interior_iff_mem_nhds.mp
    ((chartAt (EuclideanHalfSpace 4) p).mem_interior_extend_target
      (mem_chart_target _ p) hi)

theorem signedCoefficient_continuousOn (p : Fc) (a : OmegaF x d n hn 4) :
    letI := capFilledChartedSpace x d n hn
    ContinuousOn (filledSignedCoefficient x d n hn p a) (extChartAt IF p).target := by
  letI := capFilledChartedSpace x d n hn
  intro z hz
  have hs : ContinuousWithinAt (filledSign x d n p) (extChartAt IF p).target z :=
    continuousWithinAt_const.congr_of_eventuallyEq
      (filledSign_germ x d n hn p z hz) rfl
  exact hs.smul (nativeChartCoefficient_continuousOn IF 4 p filledFrame a z hz)

theorem signedCoefficient_smoothWeight (p : Fc) (w : Fc → ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (hw : ContMDiff IF 𝓘(ℝ,ℝ) ∞ w) (a : OmegaF x d n hn 4) (z : E4),
    filledSignedCoefficient x d n hn p (smoothWeight IF 4 w hw a) z =
      filledWeightedCoefficient x d n hn p w a z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hw a z
  change filledSign x d n p z •
      (nativeCoordinate IF 4 (pointWeight IF 4 w a.val) p z) filledFrame =
    w ((extChartAt IF p).symm z) •
      (filledSign x d n p z • (nativeCoordinate IF 4 a.val p z) filledFrame)
  rw [pointWeight_coordinate]
  simp only [ContinuousAlternatingMap.smul_apply]
  exact smul_comm _ _ _

def calibratedChartForm (p : Fc) :
    letI := capFilledChartedSpace x d n hn
    SmoothBumpFunction IF p → OmegaF x d n hn 4 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro f
  exact (filledSign x d n p (extChartAt IF p p) : ℂ) •
    cutChartForm IF p f 4 standardComplexVolume

theorem calibratedChartForm_coefficient_center (p : Fc) :
    letI := capFilledChartedSpace x d n hn
    ∀ (f : SmoothBumpFunction IF p),
    filledSignedCoefficient x d n hn p (calibratedChartForm x d n hn p f)
      (extChartAt IF p p) = 1 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro f
  let z := extChartAt IF p p
  let s := filledSign x d n p z
  change s • (nativeCoordinate IF 4
    ((s : ℂ) • (cutChartForm IF p f 4 standardComplexVolume).val) p z) filledFrame = 1
  rw [nativeCoordinate_smul]
  change s • ((s : ℂ) •
    (nativeCoordinate IF 4 (cutChartForm IF p f 4 standardComplexVolume).val p z) filledFrame) = 1
  rw [cutChartForm_center, standardComplexVolume_frame]
  rw [smul_eq_mul, mul_one, Complex.real_smul]
  have hs : s ^ 2 = 1 := GC01.actualFilledCoordinateCalibration_sq x d n p ((𝓡∂ 4).symm z)
  have hs' : s * s = 1 := by simpa only [pow_two] using hs
  exact_mod_cast hs'
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
