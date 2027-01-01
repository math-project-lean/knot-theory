import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E01NativeReadout
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual real mollifiers on the original full Euclidean chart. The scale is
chosen from the requested chart margin, not an assumed unit-integral kernel. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeMollifiers

def rawBump (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : NativeE d) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

def bumpMass (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ℝ :=
  ∫ x : NativeE d, rawBump d ε hε x

def mollifier (d : ℕ) (ε : ℝ) (hε : 0 < ε) (x : NativeE d) : ℝ :=
  (bumpMass d ε hε)⁻¹ * rawBump d ε hε x

theorem rawBump_integrable (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Integrable (rawBump d ε hε : NativeE d → ℝ) :=
  (rawBump d ε hε).continuous.integrable_of_hasCompactSupport
    (rawBump d ε hε).hasCompactSupport

theorem bumpMass_pos (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    0 < bumpMass d ε hε := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (rawBump d ε hε).nonneg)
    (rawBump_integrable d ε hε)).2
  rw [(rawBump d ε hε).support_eq]
  exact Metric.measure_ball_pos volume 0 hε

theorem mollifier_integral (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (∫ x : NativeE d, mollifier d ε hε x) = 1 := by
  unfold mollifier
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (ne_of_gt (bumpMass_pos d ε hε))

theorem mollifier_nonneg (d : ℕ) (ε : ℝ) (hε : 0 < ε) (x : NativeE d) :
    0 ≤ mollifier d ε hε x :=
  mul_nonneg (inv_nonneg.mpr (le_of_lt (bumpMass_pos d ε hε)))
    (rawBump d ε hε).nonneg

theorem mollifier_smooth (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollifier d ε hε) :=
  contDiff_const.mul (rawBump d ε hε).contDiff

theorem mollifier_zero_of_radius (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (x : NativeE d) (hx : ε ≤ ‖x‖) : mollifier d ε hε x = 0 := by
  unfold mollifier
  rw [(rawBump d ε hε).zero_of_le_dist (by simpa [rawBump] using hx), mul_zero]

theorem mollifier_even (d : ℕ) (ε : ℝ) (hε : 0 < ε) (x : NativeE d) :
    mollifier d ε hε (-x) = mollifier d ε hε x := by
  simp only [mollifier, (rawBump d ε hε).neg]

theorem mollifier_compact (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (mollifier d ε hε) :=
  (rawBump d ε hε).hasCompactSupport.mul_left

/-- Literal convolution action on finite real coefficients. -/
def smoothTest (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : NativeE d → NativeE r) (x : NativeE d) : NativeE r :=
  ∫ y : NativeE d, mollifier d ε hε y • f (x - y)

/-- No evaluation outside the chart margin can contribute to convolution. -/
theorem smoothTest_zero_outside_inflation (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (K : Set (NativeE d)) (f : NativeE d → NativeE r)
    (hf : ∀ z ∉ K, f z = 0) (x : NativeE d)
    (hx : ∀ z ∈ K, ε ≤ ‖x - z‖) : smoothTest d r ε hε f x = 0 := by
  unfold smoothTest
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  by_cases hy : x - y ∈ K
  · have hr : ε ≤ ‖y‖ := by simpa using hx (x - y) hy
    rw [mollifier_zero_of_radius d ε hε y hr, zero_smul]
    rfl
  · rw [hf (x - y) hy, smul_zero]
    rfl

/-- Actual E01 stage consumer with exactly the original compact support. -/
theorem smoothTest_stage_margin (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (K U : Set (NativeE d)) (f : NativeCompactTestStages.testStage d r K)
    (hmargin : ∀ x ∉ U, ∀ z ∈ K, ε ≤ ‖x - z‖) :
    ∀ x ∉ U, smoothTest d r ε hε f x = 0 := by
  intro x hx
  exact smoothTest_zero_outside_inflation d r ε hε K f f.property.2 x (hmargin x hx)

theorem smoothTest_eq_convolution (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : NativeE d → NativeE r) :
    smoothTest d r ε hε f =
      convolution (mollifier d ε hε) f (ContinuousLinearMap.lsmul ℝ ℝ) volume := rfl

theorem smoothTest_contDiff (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : NativeE d → NativeE r) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (smoothTest d r ε hε f) := by
  rw [smoothTest_eq_convolution]
  exact (mollifier_compact d ε hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifier_smooth d ε hε) hf

/-- Actual E01 test-stage output after smoothing inside a specified margin. -/
def smoothStage (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (K L : Set (NativeE d)) (f : NativeCompactTestStages.testStage d r K)
    (hmargin : ∀ x ∉ L, ∀ z ∈ K, ε ≤ ‖x - z‖) :
    NativeCompactTestStages.testStage d r L :=
  ⟨smoothTest d r ε hε f,
    smoothTest_contDiff d r ε hε f f.property.1.continuous.locallyIntegrable,
    smoothTest_stage_margin d r ε hε K L f hmargin⟩

/-- Geometric support inflation uses the actual Euclidean chart metric. -/
theorem smoothTest_ball_inflation (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (c : NativeE d) (R : ℝ) (f : NativeE d → NativeE r)
    (hf : ∀ z ∉ Metric.closedBall c R, f z = 0) (x : NativeE d)
    (hx : R + ε ≤ dist x c) : smoothTest d r ε hε f x = 0 := by
  apply smoothTest_zero_outside_inflation d r ε hε (Metric.closedBall c R) f hf x
  intro z hz
  have hz' : dist z c ≤ R := hz
  have ht := dist_triangle x z c
  simp only [dist_eq_norm] at ht hx hz'
  linarith

theorem smoothTest_compact (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : NativeE d → NativeE r) (hf : HasCompactSupport f) :
    HasCompactSupport (smoothTest d r ε hε f) := by
  rw [smoothTest_eq_convolution]
  exact (mollifier_compact d ε hε).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf

/-- Differentiation may be placed on the actual constructed mollifier. -/
theorem smoothTest_fderiv_left (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : NativeE d → NativeE r) (hf : LocallyIntegrable f volume) (x : NativeE d) :
    fderiv ℝ (smoothTest d r ε hε f) x =
      convolution (fderiv ℝ (mollifier d ε hε)) f
        (ContinuousLinearMap.precompL (NativeE d) (ContinuousLinearMap.lsmul ℝ ℝ)) volume x := by
  rw [smoothTest_eq_convolution]
  exact ((mollifier_compact d ε hε).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((mollifier_smooth d ε hε).of_le (by simp)) hf x).fderiv

/-- On actual smooth compact tests, differentiation may also be placed on the test. -/
theorem smoothTest_fderiv_right (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : NativeE d → NativeE r) (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f)
    (x : NativeE d) :
    fderiv ℝ (smoothTest d r ε hε f) x =
      convolution (mollifier d ε hε) (fderiv ℝ f)
        (ContinuousLinearMap.precompR (NativeE d) (ContinuousLinearMap.lsmul ℝ ℝ)) volume x := by
  rw [smoothTest_eq_convolution]
  exact (hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (mollifier_smooth d ε hε).continuous.locallyIntegrable hf x).fderiv

theorem smoothTest_integral (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : NativeE d → NativeE r) (hf : Integrable f volume) :
    (∫ x, smoothTest d r ε hε f x) = ∫ x, f x := by
  rw [smoothTest_eq_convolution, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    ((mollifier_smooth d ε hε).continuous.integrable_of_hasCompactSupport
      (mollifier_compact d ε hε)) hf]
  simp [mollifier_integral]

#print axioms bumpMass_pos
#print axioms mollifier_integral
#print axioms mollifier_smooth
#print axioms smoothTest_stage_margin
#print axioms smoothStage
#print axioms smoothTest_fderiv_left
#print axioms smoothTest_fderiv_right
end NativeMollifiers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
