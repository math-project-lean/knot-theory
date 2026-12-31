import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeFrame

/-! Actual cone tangent/cotangent duality and the Cartesian determinant. No
new Euclidean norm or measure instance is installed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace Matrix

namespace KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.SharedGeometry

/-- Actual cone covector pairing in the proved dual orthonormal frame. -/
def cometric (nu : ℝ) (z : E2) (a b : E2 →L[ℝ] ℝ) : ℝ :=
  a (radialUnit z) * b (radialUnit z) + a (coneAngularUnit nu z) * b (coneAngularUnit nu z)

/-- Raising a genuine covector using the cone metric. -/
def sharp (nu : ℝ) (z : E2) (a : E2 →L[ℝ] ℝ) : E2 :=
  a (radialUnit z) • radialUnit z + a (coneAngularUnit nu z) • coneAngularUnit nu z

/-- Lowering a genuine tangent using the cone metric. -/
def flat (nu : ℝ) (z u : E2) : E2 →L[ℝ] ℝ :=
  radialForm z u • radialForm z + coneAngularForm nu z u • coneAngularForm nu z

theorem flat_apply (nu : ℝ) (z u v : E2) : flat nu z u v = metric nu z u v := rfl

theorem covector_expansion {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0)
    (a : E2 →L[ℝ] ℝ) :
    a (radialUnit z) • radialForm z + a (coneAngularUnit nu z) • coneAngularForm nu z = a := by
  apply ContinuousLinearMap.ext
  intro u
  have h := congrArg a (cone_frame_expansion hnu hz u)
  simpa [mul_comm] using h

theorem flat_sharp {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0)
    (a : E2 →L[ℝ] ℝ) : flat nu z (sharp nu z a) = a := by
  simp only [flat, sharp, map_add, map_smul, smul_eq_mul,
    radialForm_radialUnit hz, radialForm_coneAngularUnit, coneAngularForm_radialUnit,
    coneAngularForm_coneAngularUnit hnu hz, mul_one, mul_zero, add_zero, zero_add]
  exact covector_expansion hnu hz a

theorem sharp_flat {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0)
    (u : E2) : sharp nu z (flat nu z u) = u := by
  simp only [sharp, flat, add_apply, smul_apply,
    smul_eq_mul, radialForm_radialUnit hz, radialForm_coneAngularUnit,
    coneAngularForm_radialUnit, coneAngularForm_coneAngularUnit hnu hz,
    mul_one, mul_zero, add_zero, zero_add]
  exact cone_frame_expansion hnu hz u

theorem metric_sharp {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0)
    (a : E2 →L[ℝ] ℝ) (u : E2) : metric nu z (sharp nu z a) u = a u := by
  rw [← flat_apply, flat_sharp hnu hz]

theorem cometric_flat {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0)
    (u v : E2) : cometric nu z (flat nu z u) (flat nu z v) = metric nu z u v := by
  simp [cometric, flat, metric, hz, hnu]

theorem cometric_self_nonneg (nu : ℝ) (z : E2) (a : E2 →L[ℝ] ℝ) :
    0 ≤ cometric nu z a a := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem cometric_self_eq_zero_iff {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0)
    (a : E2 →L[ℝ] ℝ) : cometric nu z a a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hr : a (radialUnit z) = 0 := by
      dsimp only [cometric] at h
      nlinarith [sq_nonneg (a (coneAngularUnit nu z))]
    have ha : a (coneAngularUnit nu z) = 0 := by
      dsimp only [cometric] at h
      nlinarith [sq_nonneg (a (radialUnit z))]
    simpa [hr, ha] using (covector_expansion hnu hz a).symm
  · rintro rfl; simp [cometric]

theorem cometric_thetaForm (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    cometric nu z (thetaForm z) (thetaForm z) = nu ^ 2 / ‖z‖ ^ 2 := by
  rw [thetaForm_eq hz]
  simp [cometric, coneAngularUnit, hz]
  ring

/-- Matrix of the actual orthonormal cone coframe in fixed Cartesian coordinates. -/
def coframeMatrix (nu : ℝ) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![radialForm z (EuclideanSpace.single 0 1), radialForm z (EuclideanSpace.single 1 1)],
    ![coneAngularForm nu z (EuclideanSpace.single 0 1),
      coneAngularForm nu z (EuclideanSpace.single 1 1)]]

theorem coframeMatrix_det (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    (coframeMatrix nu z).det = nu⁻¹ := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs : z 0 ^ 2 + z 1 ^ 2 = ‖z‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp [coframeMatrix, Matrix.det_fin_two, radialForm_apply, angularForm_apply,
    coneAngularForm_apply, radialUnit, angularUnit, inner_coordinates, quarterTurn]
  field_simp
  rw [hs]

/-- Cartesian Gram matrix of the actual cone metric. -/
def metricMatrix (nu : ℝ) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => metric nu z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem metricMatrix_eq (nu : ℝ) (z : E2) :
    metricMatrix nu z = (coframeMatrix nu z).transpose * coframeMatrix nu z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metricMatrix, coframeMatrix, metric, Matrix.mul_apply, Fin.sum_univ_succ]

theorem metricMatrix_det (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    (metricMatrix nu z).det = nu⁻¹ ^ 2 := by
  rw [metricMatrix_eq, Matrix.det_mul, Matrix.det_transpose, coframeMatrix_det nu hz]
  ring

/-- The genuine Cartesian cone volume coefficient is the positive square-root determinant. -/
theorem metricMatrix_sqrt_det {nu : ℝ} (hnu : 0 < nu) {z : E2} (hz : z ≠ 0) :
    Real.sqrt (metricMatrix nu z).det = nu⁻¹ := by
  rw [metricMatrix_det nu hz, Real.sqrt_sq (le_of_lt (inv_pos.mpr hnu))]

end KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
