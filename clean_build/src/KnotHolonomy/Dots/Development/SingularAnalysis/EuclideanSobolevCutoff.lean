import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSchwartzCore
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Actual compact cutoffs for the critical four-dimensional Sobolev estimate

All measures and derivatives here are on the fixed Euclidean E4 model. The cutoff
and its derivative constant are actual Mathlib smooth functions and seminorms;
they are not assumptions providing the desired embedding.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory Filter
open scoped SchwartzMap ENNReal NNReal Topology

namespace KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSobolev

abbrev Base := KnotHolonomy.Dots.SharedGeometry.E4

/-- The explicit finite GNS constant from the pinned proof for dimension four and exponent two. -/
def gnsConstant : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Base) 2

/-- The fixed bump has inner radius 1 and outer radius 2. -/
def unitBump : ContDiffBump (0 : Base) := ⟨1, 2, by norm_num, by norm_num⟩

def cutoff (n : ℕ) : ContDiffBump (0 : Base) :=
  ⟨n + 1, 2 * (n + 1), by positivity, by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith⟩

theorem cutoff_scaling (n : ℕ) (x : Base) :
    cutoff n x = unitBump (((n : ℝ) + 1)⁻¹ • x) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [ContDiffBump.apply, cutoff, unitBump, hn]

/-- An actual compactly supported Schwartz function used to define a numerical derivative bound. -/
def unitSchwartz : 𝓢(Base, ℝ) := unitBump.hasCompactSupport.toSchwartzMap unitBump.contDiff

/-- A finite, nonnegative constant defined from the fixed smooth cutoff, independent of n and fields. -/
def cutoffDerivativeConstant : ℝ≥0 :=
  ⟨SchwartzMap.seminorm ℝ 0 1 unitSchwartz, apply_nonneg (SchwartzMap.seminorm ℝ 0 1) unitSchwartz⟩

theorem norm_fderiv_unitBump_le (x : Base) :
    ‖fderiv ℝ unitBump x‖ ≤ cutoffDerivativeConstant := by
  have h := SchwartzMap.le_seminorm ℝ 0 1 unitSchwartz x
  change ‖fderiv ℝ (unitSchwartz : Base → ℝ) x‖ ≤ SchwartzMap.seminorm ℝ 0 1 unitSchwartz
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using h

theorem norm_fderiv_cutoff_le (n : ℕ) (x : Base) :
    ‖fderiv ℝ (cutoff n) x‖ ≤ cutoffDerivativeConstant := by
  have hfun : (fun y => cutoff n y) = (fun y => unitBump (((n : ℝ) + 1)⁻¹ • y)) :=
    funext (cutoff_scaling n)
  rw [show (cutoff n : Base → ℝ) = _ from hfun, fderiv_comp_smul, norm_smul]
  have hinv : ‖((n : ℝ) + 1)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  calc
    _ ≤ 1 * ‖fderiv ℝ unitBump (((n : ℝ) + 1)⁻¹ • x)‖ :=
      mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ ≤ _ := by simpa using norm_fderiv_unitBump_le (((n : ℝ) + 1)⁻¹ • x)

theorem cutoff_eventually_one (x : Base) : ∀ᶠ n : ℕ in atTop, cutoff n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (cutoff n).one_of_mem_closedBall
  change dist x 0 ≤ (n : ℝ) + 1
  rw [dist_zero_right]
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Literal compact cutoff of an actual field. -/
def cut (n : ℕ) (f : Base → F) : Base → F := fun x => cutoff n x • f x

theorem cut_contDiff {f : Base → F} (hf : ContDiff ℝ 1 f) (n : ℕ) : ContDiff ℝ 1 (cut n f) :=
  (cutoff n).contDiff.smul hf

theorem cut_hasCompactSupport (n : ℕ) (f : Base → F) : HasCompactSupport (cut n f) :=
  (cutoff n).hasCompactSupport.smul_right

theorem cut_tendsto (f : Base → F) (x : Base) : Tendsto (fun n => cut n f x) atTop (𝓝 (f x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [cutoff_eventually_one x] with n hn
  simp [cut, hn]

/-- Actual product differentiation gives a uniform majorant in the unchanged Euclidean norm. -/
theorem norm_fderiv_cut_le {f : Base → F} (hf : ContDiff ℝ 1 f) (n : ℕ) (x : Base) :
    ‖fderiv ℝ (cut n f) x‖ ≤ ‖fderiv ℝ f x‖ + cutoffDerivativeConstant * ‖f x‖ := by
  change ‖fderiv ℝ (fun y => cutoff n y • f y) x‖ ≤ _
  rw [fderiv_fun_smul ((cutoff n).contDiff.differentiable one_ne_zero x)
    (hf.differentiable one_ne_zero x)]
  calc
    _ ≤ ‖cutoff n x • fderiv ℝ f x‖ + ‖(fderiv ℝ (cutoff n) x).smulRight (f x)‖ := norm_add_le _ _
    _ = ‖cutoff n x‖ * ‖fderiv ℝ f x‖ + ‖fderiv ℝ (cutoff n) x‖ * ‖f x‖ := by
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    _ ≤ 1 * ‖fderiv ℝ f x‖ + cutoffDerivativeConstant * ‖f x‖ := by
      gcongr
      · simpa [Real.norm_eq_abs, abs_of_nonneg (cutoff n).nonneg] using (cutoff n).le_one (x := x)
      · exact norm_fderiv_cutoff_le n x
    _ = _ := by simp


/-- The pinned genuine GNS theorem at the critical four-dimensional exponents. -/
theorem compact_gns {f : Base → F} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    eLpNorm f 4 (volume : Measure Base) ≤ gnsConstant * eLpNorm (fderiv ℝ f) 2 volume := by
  have hn : Module.finrank ℝ Base = 4 := by simp [Base, KnotHolonomy.Dots.SharedGeometry.E4]
  simpa [gnsConstant] using
    (eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Base) hf hc
      (p := (2 : ℝ≥0)) (p' := (4 : ℝ≥0)) (by norm_num) (by rw [hn]; norm_num)
      (by rw [hn]; norm_num))

end KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSobolev
