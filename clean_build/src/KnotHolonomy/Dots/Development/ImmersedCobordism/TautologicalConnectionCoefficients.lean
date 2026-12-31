import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalUnitFrameDerivative

/-! # Actual projector connection coefficients in the two physical unit frames -/
noncomputable section
open Set Function
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def physicalHermitianCovector (v : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  star v.1 • ContinuousLinearMap.fst ℂ ℂ ℂ + star v.2 • ContinuousLinearMap.snd ℂ ℂ ℂ

def tautologicalNorthProjectedCoefficient (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((physicalHermitianCovector (tautologicalNorthUnitValue z)).restrictScalars ℝ).comp
    (((tautologicalProjection (northSphere z)).restrictScalars ℝ).comp
      (fderiv ℝ tautologicalNorthUnitValue z))

def tautologicalSouthProjectedCoefficient (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((physicalHermitianCovector (tautologicalSouthUnitValue z)).restrictScalars ℝ).comp
    (((tautologicalProjection (southSphere z)).restrictScalars ℝ).comp
      (fderiv ℝ tautologicalSouthUnitValue z))

theorem tautologicalNorthProjectedCoefficient_apply (z h : ℂ) :
    tautologicalNorthProjectedCoefficient z h =
      physicalHermitian (tautologicalNorthUnitValue z) (fderiv ℝ tautologicalNorthUnitValue z h) :=
  tautologicalProjection_pair_with_fiber (northSphere z)
    ⟨tautologicalNorthUnitValue z, tautologicalNorthUnitValue_mem z⟩ _

theorem tautologicalSouthProjectedCoefficient_apply (z h : ℂ) :
    tautologicalSouthProjectedCoefficient z h =
      physicalHermitian (tautologicalSouthUnitValue z) (fderiv ℝ tautologicalSouthUnitValue z h) :=
  tautologicalProjection_pair_with_fiber (southSphere z)
    ⟨tautologicalSouthUnitValue z, tautologicalSouthUnitValue_mem z⟩ _

theorem tautologicalNorthProjectedCoefficient_im (z h : ℂ) :
    (tautologicalNorthProjectedCoefficient z h).im =
      tautologicalFrameScale z ^ 2 * (z.re * h.im - z.im * h.re) := by
  rw [tautologicalNorthProjectedCoefficient_apply, tautologicalNorthUnitValue_fderiv]
  change (physicalHermitian
    ((tautologicalFrameScale z : ℂ), (tautologicalFrameScale z : ℂ) * z)
    ((tautologicalFrameScaleDifferential z h : ℂ),
      (tautologicalFrameScale z : ℂ) * h + z * (tautologicalFrameScaleDifferential z h : ℂ))).im = _
  simp [physicalHermitian, Complex.mul_re, Complex.mul_im]
  ring

theorem tautologicalSouthProjectedCoefficient_im (z h : ℂ) :
    (tautologicalSouthProjectedCoefficient z h).im =
      tautologicalFrameScale z ^ 2 * (z.re * h.im - z.im * h.re) := by
  rw [tautologicalSouthProjectedCoefficient_apply, tautologicalSouthUnitValue_fderiv]
  change (physicalHermitian
    (z * (tautologicalFrameScale z : ℂ), (tautologicalFrameScale z : ℂ))
    (z * (tautologicalFrameScaleDifferential z h : ℂ) + (tautologicalFrameScale z : ℂ) * h,
      (tautologicalFrameScaleDifferential z h : ℂ))).im = _
  simp [physicalHermitian, Complex.mul_re, Complex.mul_im]
  ring

theorem tautologicalFrameScale_sq_inverse (z : ℂ) :
    tautologicalFrameScale z ^ 2 = (1 + Complex.normSq z)⁻¹ := by
  rw [← one_div]
  exact (eq_div_iff (sphere_chart_denominator_pos z).ne').mpr (tautologicalFrameScale_sq z)

def tautologicalLocalConnectionForm (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (1 + Complex.normSq z)⁻¹ • (z.re • Complex.imCLM - z.im • Complex.reCLM)

theorem tautologicalLocalConnectionForm_smooth : ContDiff ℝ ∞ tautologicalLocalConnectionForm := by
  exact ((contDiff_const.add complex_normSq_smooth).inv
    (fun z => (sphere_chart_denominator_pos z).ne')).smul
      ((Complex.reCLM.contDiff.smul contDiff_const).sub (Complex.imCLM.contDiff.smul contDiff_const))

theorem tautologicalNorthProjectedCoefficient_im_connection (z h : ℂ) :
    (tautologicalNorthProjectedCoefficient z h).im = tautologicalLocalConnectionForm z h := by
  rw [tautologicalNorthProjectedCoefficient_im, tautologicalFrameScale_sq_inverse]
  rfl

theorem tautologicalSouthProjectedCoefficient_im_connection (z h : ℂ) :
    (tautologicalSouthProjectedCoefficient z h).im = tautologicalLocalConnectionForm z h := by
  rw [tautologicalSouthProjectedCoefficient_im, tautologicalFrameScale_sq_inverse]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
