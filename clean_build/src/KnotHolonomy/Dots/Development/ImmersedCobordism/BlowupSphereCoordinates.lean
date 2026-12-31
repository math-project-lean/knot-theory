import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupComplexCoordinates

/-! # Actual sphere coordinates for the two local projective-line charts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

abbrev BlowupE3 := EuclideanSpace ℝ (Fin 3)
/-- The actual round unit two-sphere, with its inherited topology. -/
abbrev BlowupSphere := Metric.sphere (0 : BlowupE3) 1

def blowupHeight (s : BlowupSphere) : ℝ := s.val 2
def blowupComplex (s : BlowupSphere) : ℂ := s.val 0 + s.val 1 * Complex.I

/-- The complex equatorial coordinate and real height satisfy the literal sphere equation. -/
theorem blowupSphere_relation (s : BlowupSphere) :
    Complex.normSq (blowupComplex s) + blowupHeight s ^ 2 = 1 := by
  have hnorm : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
  have hsq := EuclideanSpace.real_norm_sq_eq s.val
  rw [hnorm] at hsq
  rw [Fin.sum_univ_three] at hsq
  simpa [blowupComplex, blowupHeight, Complex.normSq_apply, pow_two] using hsq.symm

def northSphereVector (z : ℂ) : BlowupE3 :=
  WithLp.toLp 2 ![2 * z.re / (1 + Complex.normSq z),
    2 * z.im / (1 + Complex.normSq z), (1 - Complex.normSq z) / (1 + Complex.normSq z)]

theorem sphere_chart_denominator_pos (z : ℂ) : 0 < 1 + Complex.normSq z := by
  linarith [Complex.normSq_nonneg z]

theorem northSphereVector_norm (z : ℂ) : ‖northSphereVector z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (2 * z.re / (1 + Complex.normSq z)) ^ 2 +
    (2 * z.im / (1 + Complex.normSq z)) ^ 2 +
    ((1 - Complex.normSq z) / (1 + Complex.normSq z)) ^ 2 = 1 ^ 2
  field_simp [(sphere_chart_denominator_pos z).ne']
  simp only [Complex.normSq_apply]
  ring

/-- First sphere chart, with positive imaginary coordinate. -/
def northSphere (z : ℂ) : BlowupSphere :=
  ⟨northSphereVector z, mem_sphere_zero_iff_norm.mpr (northSphereVector_norm z)⟩

@[simp] theorem northSphere_height (z : ℂ) :
    blowupHeight (northSphere z) = (1 - Complex.normSq z) / (1 + Complex.normSq z) := rfl

theorem northSphere_complex (z : ℂ) :
    blowupComplex (northSphere z) = ((2 / (1 + Complex.normSq z) : ℝ) : ℂ) * z := by
  change ((2 * z.re / (1 + Complex.normSq z) : ℝ) : ℂ) +
    ((2 * z.im / (1 + Complex.normSq z) : ℝ) : ℂ) * Complex.I = _
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

theorem northSphere_one_add_height (z : ℂ) :
    1 + blowupHeight (northSphere z) = 2 / (1 + Complex.normSq z) := by
  rw [northSphere_height]
  field_simp [(sphere_chart_denominator_pos z).ne']
  ring

theorem northSphere_one_sub_height (z : ℂ) :
    1 - blowupHeight (northSphere z) = 2 * Complex.normSq z / (1 + Complex.normSq z) := by
  rw [northSphere_height]
  field_simp [(sphere_chart_denominator_pos z).ne']
  ring

theorem northSphere_height_ne_neg_one (z : ℂ) : blowupHeight (northSphere z) ≠ -1 := by
  have hp : 0 < 1 + blowupHeight (northSphere z) := by
    rw [northSphere_one_add_height]
    exact div_pos (by norm_num) (sphere_chart_denominator_pos z)
  linarith

/-- Actual inverse slope of the first sphere chart. -/
def northSlope (s : BlowupSphere) : ℂ := blowupComplex s / (1 + blowupHeight s : ℝ)

@[simp] theorem northSlope_northSphere (z : ℂ) : northSlope (northSphere z) = z := by
  rw [northSlope, northSphere_complex, northSphere_one_add_height]
  exact mul_div_cancel_left₀ z (by exact_mod_cast (div_pos (by norm_num : (0 : ℝ) < 2)
    (sphere_chart_denominator_pos z)).ne')

end KnotHolonomy.Dots.Development.ImmersedCobordism
