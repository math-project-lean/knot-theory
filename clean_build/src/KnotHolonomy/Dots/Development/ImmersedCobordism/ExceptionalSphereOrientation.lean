import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalNormalDerivative

/-! # The actual source orientation at the unique intersection

The south complex coordinate has tangent vectors (2,0,0) and (0,-2,0).
Together with the outward normal (0,0,-1), their determinant is +4.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def southSphereDifferentialZero : ℂ →L[ℝ] BlowupE3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(2 : ℝ) • Complex.reCLM, (-2 : ℝ) • Complex.imCLM, 0])

theorem southSphereDifferentialZero_apply (z : ℂ) :
    southSphereDifferentialZero z = WithLp.toLp 2 ![2 * z.re, -2 * z.im, 0] := by
  ext i
  fin_cases i <;> simp [southSphereDifferentialZero]

/-- The vectors used in the orientation check are actual derivatives of the actual sphere chart. -/
theorem southSphere_hasFDerivAt_zero :
    HasFDerivAt (fun z : ℂ => (southSphere z).val) southSphereDifferentialZero 0 := by
  have h0 : HasFDerivAt (fun z : ℂ => 2 * z.re / (1 + Complex.normSq z)) ((2 : ℝ) • Complex.reCLM) 0 := by
    have h := (Complex.reCLM.hasFDerivAt.const_smul (2 : ℝ)).mul
      section_inverse_real_denominator_hasFDerivAt_zero
    convert! h using 1
    simp
  have h1 : HasFDerivAt (fun z : ℂ => -2 * z.im / (1 + Complex.normSq z)) ((-2 : ℝ) • Complex.imCLM) 0 := by
    have h := (Complex.imCLM.hasFDerivAt.const_smul (-2 : ℝ)).mul
      section_inverse_real_denominator_hasFDerivAt_zero
    convert! h using 1
    simp
    ext z
    change (-2 : ℝ) * z.im = -(2 * z.im)
    ring
  have h2 : HasFDerivAt (fun z : ℂ => (Complex.normSq z - 1) / (1 + Complex.normSq z)) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have h := (complex_normSq_hasFDerivAt_zero.sub (hasFDerivAt_const (x := (0 : ℂ)) (1 : ℝ))).mul
      section_inverse_real_denominator_hasFDerivAt_zero
    convert! h using 1
    simp
  have hp : HasFDerivAt (fun z : ℂ => ![2 * z.re / (1 + Complex.normSq z),
      -2 * z.im / (1 + Complex.normSq z), (Complex.normSq z - 1) / (1 + Complex.normSq z)])
      (ContinuousLinearMap.pi ![(2 : ℝ) • Complex.reCLM, (-2 : ℝ) • Complex.imCLM, 0]) 0 := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hp
  convert! h using 1
  funext z
  rw [southSphere_coordinates]
  ext i
  fin_cases i <;> simp
  ring

/-- Outward-normal-first orientation of the actual round sphere agrees with
south-coordinate (Re μ,Im μ) orientation at the unique section zero. -/
theorem southSphere_outward_frame_det :
    Matrix.det (fun i j : Fin 3 =>
      (![ (southSphere 0).val,
        (fderiv ℝ (fun z : ℂ => (southSphere z).val) 0) 1,
        (fderiv ℝ (fun z : ℂ => (southSphere z).val) 0) Complex.I ] j) i) = 4 := by
  rw [southSphere_hasFDerivAt_zero.fderiv]
  norm_num [Matrix.det_fin_three, southSphere_coordinates, southSphereDifferentialZero_apply]

/-- Both base-chart directions are reciprocal; their actual real Jacobians are positive. -/
theorem sphere_inverse_real_jacobian (z : ℂ) (hz : z ≠ 0) :
    LinearMap.det (fderiv ℝ (fun w : ℂ => w⁻¹) z).toLinearMap = Complex.normSq (-(z ^ 2)⁻¹) := by
  rw [((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).toLinearMap.restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq, LinearMap.det_ring]
  simp

theorem sphere_inverse_real_jacobian_pos (z : ℂ) (hz : z ≠ 0) :
    0 < LinearMap.det (fderiv ℝ (fun w : ℂ => w⁻¹) z).toLinearMap := by
  rw [sphere_inverse_real_jacobian z hz]
  exact Complex.normSq_pos.mpr (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hz)))

end KnotHolonomy.Dots.Development.ImmersedCobordism
