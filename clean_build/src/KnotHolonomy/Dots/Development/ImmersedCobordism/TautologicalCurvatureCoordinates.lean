import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalConnectionChartSquares

/-! # Actual antisymmetrized derivative of the local connection coefficient

The sign of iF/(2*pi) is recorded as a coordinate density only. No intrinsic
integral or characteristic-class identification is asserted here.
-/
noncomputable section
open Set Function
open scoped ContDiff
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def tautologicalAreaInsertion : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM

def tautologicalInverseDenominatorDifferential (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-((1 + Complex.normSq z) ^ 2)⁻¹) • tautologicalNormSqDifferential z

theorem tautologicalInverseDenominator_hasFDerivAt (z : ℂ) :
    HasFDerivAt (fun w : ℂ => (1 + Complex.normSq w)⁻¹)
      (tautologicalInverseDenominatorDifferential z) z := by
  have h := (hasDerivAt_inv (sphere_chart_denominator_pos z).ne').hasFDerivAt.comp z
    ((hasFDerivAt_const (x := z) (1 : ℝ)).add (tautologicalNormSq_hasFDerivAt z))
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  change (-((1 + Complex.normSq z) ^ 2)⁻¹) * tautologicalNormSqDifferential z v =
    (0 + tautologicalNormSqDifferential z v) * (-((1 + Complex.normSq z) ^ 2)⁻¹)
  ring

def tautologicalLocalConnectionDifferential (z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (1 + Complex.normSq z)⁻¹ • tautologicalAreaInsertion +
    (tautologicalInverseDenominatorDifferential z).smulRight (tautologicalAreaInsertion z)

theorem tautologicalLocalConnectionForm_hasFDerivAt (z : ℂ) :
    HasFDerivAt tautologicalLocalConnectionForm (tautologicalLocalConnectionDifferential z) z :=
  (tautologicalInverseDenominator_hasFDerivAt z).smul tautologicalAreaInsertion.hasFDerivAt

theorem tautologicalLocalConnectionForm_fderiv (z : ℂ) :
    fderiv ℝ tautologicalLocalConnectionForm z = tautologicalLocalConnectionDifferential z :=
  (tautologicalLocalConnectionForm_hasFDerivAt z).fderiv

def tautologicalLocalCurvatureValue (z v w : ℂ) : ℝ :=
  (fderiv ℝ tautologicalLocalConnectionForm z v) w -
    (fderiv ℝ tautologicalLocalConnectionForm z w) v

theorem tautologicalLocalCurvatureValue_formula (z v w : ℂ) :
    tautologicalLocalCurvatureValue z v w =
      2 * (v.re * w.im - v.im * w.re) / (1 + Complex.normSq z) ^ 2 := by
  rw [tautologicalLocalCurvatureValue, tautologicalLocalConnectionForm_fderiv]
  change ((1 + Complex.normSq z)⁻¹ * (v.re * w.im - v.im * w.re) +
    (-((1 + Complex.normSq z) ^ 2)⁻¹) * (2 * (z.re * v.re + z.im * v.im)) * (z.re * w.im - z.im * w.re)) -
    ((1 + Complex.normSq z)⁻¹ * (w.re * v.im - w.im * v.re) +
    (-((1 + Complex.normSq z) ^ 2)⁻¹) * (2 * (z.re * w.re + z.im * w.im)) * (z.re * v.im - z.im * v.re)) = _
  have hd := (sphere_chart_denominator_pos z).ne'
  field_simp [hd]
  simp only [Complex.normSq_apply]
  ring

theorem tautologicalLocalCurvatureValue_standard (z : ℂ) :
    tautologicalLocalCurvatureValue z 1 Complex.I = 2 / (1 + Complex.normSq z) ^ 2 := by
  rw [tautologicalLocalCurvatureValue_formula]
  norm_num

/-- The coefficient of d(A/(2*pi*i)) for the proved A=i*a is positive.
This normalization has the opposite sign from iF/(2*pi). -/
theorem tautological_curvature_div_two_pi_density (z : ℂ) :
    tautologicalLocalCurvatureValue z 1 Complex.I / (2 * Real.pi) =
      1 / (Real.pi * (1 + Complex.normSq z) ^ 2) := by
  rw [tautologicalLocalCurvatureValue_standard]
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos z).ne']

/-- With A=i*a, iF/(2*pi) has negative coefficient in the positive complex base chart. -/
theorem tautological_i_curvature_density (z : ℂ) :
    -(tautologicalLocalCurvatureValue z 1 Complex.I) / (2 * Real.pi) =
      -1 / (Real.pi * (1 + Complex.normSq z) ^ 2) := by
  rw [tautologicalLocalCurvatureValue_standard]
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos z).ne']

end KnotHolonomy.Dots.Development.ImmersedCobordism
