import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalAngularForm

/-! # Literal angular-coordinate expressions in both actual blow-up charts -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem physicalHermitian_north_blowdown (v h : ℂ × ℂ) :
    physicalHermitian (northCanonicalBlowdown v) ((northCanonicalDifferential v).restrictScalars ℝ h) =
      (1 + (Complex.normSq v.1 : ℂ)) * (star v.2 * h.2) +
        (Complex.normSq v.2 : ℂ) * (star v.1 * h.1) := by
  change star v.2 * h.2 + star (v.1 * v.2) * (v.1 * h.2 + v.2 * h.1) = _
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp only [star_mul, Complex.star_def]
  ring

theorem physicalHermitian_south_blowdown (v h : ℂ × ℂ) :
    physicalHermitian (southCanonicalBlowdown v) ((southCanonicalDifferential v).restrictScalars ℝ h) =
      (1 + (Complex.normSq v.1 : ℂ)) * (star v.2 * h.2) +
        (Complex.normSq v.2 : ℂ) * (star v.1 * h.1) := by
  change star (v.1 * v.2) * (v.1 * h.2 + v.2 * h.1) + star v.2 * h.2 = _
  rw [add_comm]
  exact physicalHermitian_north_blowdown v h

theorem complex_angular_numerator (u h : ℂ) (hu : u ≠ 0) :
    (star u * h).im = Complex.normSq u * (h / u).im := by
  have he : star u * h = (Complex.normSq u : ℂ) * (h / u) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    field_simp [hu]
  rw [he]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem localBlowupAngularChart_north_formula (v h : ℂ × ℂ) (hu : v.2 ≠ 0) :
    localBlowupAngularChart northBlowupFrom v h =
      ((h.2 / v.2).im + tautologicalLocalConnectionForm v.1 h.1) / (2 * Real.pi) := by
  rw [localBlowupAngularChart_north_actual, physicalAngularCovector_apply,
    physicalHermitian_north_blowdown, tautologicalLocalConnectionForm_complex]
  simp only [northCanonicalBlowdown, Complex.normSq_mul, Complex.add_im, Complex.mul_im,
    Complex.add_re, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    add_zero, zero_mul]
  have he := complex_angular_numerator v.2 h.2 hu
  simp only [Complex.mul_im] at he
  rw [he]
  field_simp [Real.pi_ne_zero, (sphere_chart_denominator_pos v.1).ne',
    (Complex.normSq_pos.mpr hu).ne']

theorem localBlowupAngularChart_south_formula (v h : ℂ × ℂ) (hu : v.2 ≠ 0) :
    localBlowupAngularChart southBlowupFrom v h =
      ((h.2 / v.2).im + tautologicalLocalConnectionForm v.1 h.1) / (2 * Real.pi) := by
  calc
    localBlowupAngularChart southBlowupFrom v h = localBlowupAngularChart northBlowupFrom v h := by
      rw [localBlowupAngularChart_south_actual, localBlowupAngularChart_north_actual,
        physicalAngularCovector_apply, physicalAngularCovector_apply,
        physicalHermitian_south_blowdown, physicalHermitian_north_blowdown]
      simp only [southCanonicalBlowdown, northCanonicalBlowdown]
      rw [add_comm (Complex.normSq (v.1 * v.2))]
    _ = _ := localBlowupAngularChart_north_formula v h hu


end KnotHolonomy.Dots.Development.ImmersedCobordism
