import KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalAxisCutoff
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeDuality
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Genuine logarithmic cutoff differentials and radial cone energy. The
inverse radius remains explicit, and the origin is handled through the proved
zero germ rather than differentiation of a totalized logarithm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry

namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
open NormalCone

/-- Actual ordinary derivative of the fixed smooth transition. -/
def transitionDerivative (s : ℝ) : ℝ := deriv Real.smoothTransition s

theorem transitionDerivative_continuous : Continuous transitionDerivative :=
  (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)

/-- Literal radial coefficient, including its inverse-radius factor. -/
def cutoffSlope (L r : ℝ) : ℝ := transitionDerivative (logScale L r) / (L * r)

def cutoffDifferential (L : ℝ) (z : E2) : E2 →L[ℝ] ℝ := cutoffSlope L ‖z‖ • radialForm z

/-- True Fréchet derivative at each actual punctured normal point. -/
theorem planeCutoff_fderiv_nonzero (L : ℝ) {z : E2} (hz : z ≠ 0) :
    fderiv ℝ (planeCutoff L) z = cutoffDifferential L z := by
  have hl := (Real.hasDerivAt_log (norm_ne_zero_iff.mpr hz)).comp_hasFDerivAt z (norm_hasFDerivAt hz)
  have hs : HasFDerivAt (fun w : E2 => logScale L ‖w‖)
      (L⁻¹ • (‖z‖⁻¹ • radialForm z)) z := by
    convert (hl.add_const (2 * L)).const_smul L⁻¹ using 1
    funext w
    simp only [logScale, Function.comp_def, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have ht : HasDerivAt Real.smoothTransition (transitionDerivative (logScale L ‖z‖)) (logScale L ‖z‖) :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) _).hasDerivAt
  have hc := ht.comp_hasFDerivAt z hs
  have hactual := hc.congr_of_eventuallyEq (planeCutoff_eventually (L := L) hz)
  rw [hactual.fderiv]
  ext u
  simp only [cutoffDifferential, cutoffSlope, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The genuine differential at the axis follows from a neighborhood of exact vanishing. -/
theorem planeCutoff_fderiv_zero {L : ℝ} (hL : 0 < L) :
    fderiv ℝ (planeCutoff L) (0 : E2) = 0 := by
  rw [(planeCutoff_zero_germ hL).fderiv_eq]
  exact (hasFDerivAt_const (0 : ℝ) (0 : E2)).fderiv

/-- Global actual differential, with genuine regularity supplied by positive logarithmic width. -/
theorem planeCutoff_fderiv {L : ℝ} (hL : 0 < L) (z : E2) :
    fderiv ℝ (planeCutoff L) z = cutoffDifferential L z := by
  by_cases hz : z = 0
  · subst z
    rw [planeCutoff_fderiv_zero hL]
    simp [cutoffDifferential, cutoffSlope]
  · exact planeCutoff_fderiv_nonzero L hz

/-- The true error differential is the negative of the cutoff differential. -/
theorem cutoffError_fderiv {L : ℝ} (hL : 0 < L) (z : E2) :
    fderiv ℝ (cutoffError L) z = -cutoffDifferential L z := by
  have hd := (hasFDerivAt_const (1 : ℝ) z).sub
    (((planeCutoff_contDiff hL).differentiable (by simp) z).hasFDerivAt)
  change HasFDerivAt (cutoffError L) (0 - fderiv ℝ (planeCutoff L) z) z at hd
  rw [hd.fderiv, zero_sub, planeCutoff_fderiv hL]

/-- Exact radial physical energy in the genuine normal cone cometric. -/
theorem cutoffDifferential_cometric (nu L : ℝ) {z : E2} (hz : z ≠ 0) :
    cometric nu z (cutoffDifferential L z) (cutoffDifferential L z) = cutoffSlope L ‖z‖ ^ 2 := by
  simp [cometric, cutoffDifferential, radialForm_radialUnit hz]
  ring

/-- Actual cutoff energy has the same radial expression, with a separately proved zero value at the axis. -/
theorem planeCutoff_cometric {L : ℝ} (hL : 0 < L) (nu : ℝ) (z : E2) :
    cometric nu z (fderiv ℝ (planeCutoff L) z) (fderiv ℝ (planeCutoff L) z) = cutoffSlope L ‖z‖ ^ 2 := by
  rw [planeCutoff_fderiv hL]
  by_cases hz : z = 0
  · subst z
    simp [cometric, cutoffDifferential, cutoffSlope]
  · exact cutoffDifferential_cometric nu L hz

/-- No sign or additional cone factor is lost when passing to the approximation error. -/
theorem cutoffError_cometric {L : ℝ} (hL : 0 < L) (nu : ℝ) (z : E2) :
    cometric nu z (fderiv ℝ (cutoffError L) z) (fderiv ℝ (cutoffError L) z) = cutoffSlope L ‖z‖ ^ 2 := by
  rw [cutoffError_fderiv hL]
  have he := planeCutoff_cometric hL nu z
  rw [planeCutoff_fderiv hL] at he
  simpa [cometric] using he

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
