import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalConnectionCoefficients

/-! # Full imaginary unit-frame coefficients of the actual projected connection -/
noncomputable section
open Set Function
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def tautologicalNormSqDifferential (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • (z.re • Complex.reCLM + z.im • Complex.imCLM)

theorem tautologicalNormSq_hasFDerivAt (z : ℂ) :
    HasFDerivAt Complex.normSq (tautologicalNormSqDifferential z) z := by
  have hr : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h := (hr.mul hr).add (hi.mul hi)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  change 2 * (z.re * v.re + z.im * v.im) =
    (z.re * v.re + z.re * v.re) + (z.im * v.im + z.im * v.im)
  ring

/-- Differentiate the actual normalization a(z)^2(1+|z|^2)=1. -/
theorem tautologicalFrameScale_differential_relation (z h : ℂ) :
    tautologicalFrameScale z * tautologicalFrameScaleDifferential z h * (1 + Complex.normSq z) +
      tautologicalFrameScale z ^ 2 * (z.re * h.re + z.im * h.im) = 0 := by
  have ha := tautologicalFrameScale_hasFDerivAt z
  have hD := (hasFDerivAt_const (x := z) (1 : ℝ)).add (tautologicalNormSq_hasFDerivAt z)
  have hp := (ha.mul ha).mul hD
  have he : (fun w : ℂ => tautologicalFrameScale w * tautologicalFrameScale w * (1 + Complex.normSq w)) =
      (fun _ => (1 : ℝ)) := by
    funext w
    simpa only [pow_two] using tautologicalFrameScale_sq w
  change HasFDerivAt (fun w : ℂ => tautologicalFrameScale w * tautologicalFrameScale w * (1 + Complex.normSq w)) _ z at hp
  rw [he] at hp
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ => L h) (hp.unique (hasFDerivAt_const (x := z) (1 : ℝ)))
  simp only [zero_add] at hv
  change (tautologicalFrameScale z * tautologicalFrameScale z) * (2 * (z.re * h.re + z.im * h.im)) +
    (1 + Complex.normSq z) * (tautologicalFrameScale z * tautologicalFrameScaleDifferential z h +
      tautologicalFrameScale z * tautologicalFrameScaleDifferential z h) = 0 at hv
  nlinarith

theorem tautologicalNorthProjectedCoefficient_re (z h : ℂ) :
    (tautologicalNorthProjectedCoefficient z h).re = 0 := by
  rw [tautologicalNorthProjectedCoefficient_apply, tautologicalNorthUnitValue_fderiv]
  change (physicalHermitian
    ((tautologicalFrameScale z : ℂ), (tautologicalFrameScale z : ℂ) * z)
    ((tautologicalFrameScaleDifferential z h : ℂ),
      (tautologicalFrameScale z : ℂ) * h + z * (tautologicalFrameScaleDifferential z h : ℂ))).re = 0
  have hr := tautologicalFrameScale_differential_relation z h
  simp only [Complex.normSq_apply] at hr
  simp [physicalHermitian, Complex.mul_re, Complex.mul_im]
  nlinarith

theorem tautologicalSouthProjectedCoefficient_re (z h : ℂ) :
    (tautologicalSouthProjectedCoefficient z h).re = 0 := by
  rw [tautologicalSouthProjectedCoefficient_apply, tautologicalSouthUnitValue_fderiv]
  change (physicalHermitian
    (z * (tautologicalFrameScale z : ℂ), (tautologicalFrameScale z : ℂ))
    (z * (tautologicalFrameScaleDifferential z h : ℂ) + (tautologicalFrameScale z : ℂ) * h,
      (tautologicalFrameScaleDifferential z h : ℂ))).re = 0
  have hr := tautologicalFrameScale_differential_relation z h
  simp only [Complex.normSq_apply] at hr
  simp [physicalHermitian, Complex.mul_re, Complex.mul_im]
  nlinarith

theorem tautologicalNorthProjectedCoefficient_unitary (z h : ℂ) :
    tautologicalNorthProjectedCoefficient z h = Complex.I * (tautologicalLocalConnectionForm z h : ℂ) := by
  apply Complex.ext
  · simp [tautologicalNorthProjectedCoefficient_re]
  · simp [tautologicalNorthProjectedCoefficient_im_connection]

theorem tautologicalSouthProjectedCoefficient_unitary (z h : ℂ) :
    tautologicalSouthProjectedCoefficient z h = Complex.I * (tautologicalLocalConnectionForm z h : ℂ) := by
  apply Complex.ext
  · simp [tautologicalSouthProjectedCoefficient_re]
  · simp [tautologicalSouthProjectedCoefficient_im_connection]

end KnotHolonomy.Dots.Development.ImmersedCobordism
