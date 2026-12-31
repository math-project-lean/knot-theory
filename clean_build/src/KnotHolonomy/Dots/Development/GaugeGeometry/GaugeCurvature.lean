import KnotHolonomy.Dots.Development.GaugeGeometry.LocalGauge

/-!
# Genuine nonflat gauge-curvature covariance in arbitrary real coordinates

Both sides use the actual Fréchet derivative of the supplied one-form field.
The proof differentiates the actual gauge expression, derives the inverse
rule, invokes genuine Hessian symmetry, and cancels actual SU2 inverses.
No curvature, flatness, or parallel-frame conclusion is assumed. The result
is local coordinate calculus, not a global bundle construction.
-/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual derivative of the transformed form, before inverse-rule and
Hessian-symmetry cancellation. The second derivative is the actual D(Dg). -/
theorem gaugeTransformForm_fderiv_apply (A : E → E →L[ℝ] Matrix2) (g : E → SU2)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => (g q : Matrix2))) (p u w : E) :
    (fderiv ℝ (gaugeTransformForm A g) p u) w =
      (fderiv ℝ (fun q => (g q : Matrix2)) p u * A p w +
        (g p : Matrix2) * (fderiv ℝ A p u) w) * ((g p)⁻¹ : SU2) +
      ((g p : Matrix2) * A p w) * fderiv ℝ (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p u -
      ((fderiv ℝ (fderiv ℝ (fun q => (g q : Matrix2))) p u) w * ((g p)⁻¹ : SU2) +
        fderiv ℝ (fun q => (g q : Matrix2)) p w *
          fderiv ℝ (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p u) := by
  have hB := (gaugeTransformForm_contDiff A g hA hg).differentiable (by simp)
  have hAd := hA.differentiable (by simp)
  have hAc := (hA.clm_apply (contDiff_const (c := w))).differentiable (by simp)
  have hgd := hg.differentiable (by simp)
  have hgi := (su2Inverse_contDiff g hg).differentiable (by simp)
  have hDG := hg.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hDGd := hDG.differentiable (by simp)
  have hDGw := (hDG.clm_apply (contDiff_const (c := w))).differentiable (by simp)
  rw [← form_coefficient_fderiv_apply (gaugeTransformForm A g) (hB p)]
  simp only [gaugeTransformForm_apply]
  rw [fderiv_fun_sub (matrix_differentiableAt_mul
      (matrix_differentiableAt_mul (hgd p) (hAc p)) (hgi p))
      (matrix_differentiableAt_mul (hDGw p) (hgi p))]
  simp only [sub_apply]
  rw [matrix_fderiv_mul_apply (matrix_differentiableAt_mul (hgd p) (hAc p)) (hgi p),
    matrix_fderiv_mul_apply (hgd p) (hAc p),
    matrix_fderiv_mul_apply (hDGw p) (hgi p),
    form_coefficient_fderiv_apply A (hAd p),
    form_coefficient_fderiv_apply (fderiv ℝ (fun q => (g q : Matrix2))) (hDGd p)]

/-- The noncommutative cancellation underlying curvature covariance.
Only the actual inverse relation is used in this algebraic step. -/
theorem gauge_curvature_algebra (G Q Gu Gw Au Aw Duw Dwu S : Matrix2)
    (hQG : Q * G = 1) :
    ((Gu * Aw + G * Duw) * Q + (G * Aw) * (-(Q * Gu * Q)) -
      (S * Q + Gw * (-(Q * Gu * Q)))) -
    ((Gw * Au + G * Dwu) * Q + (G * Au) * (-(Q * Gw * Q)) -
      (S * Q + Gu * (-(Q * Gw * Q)))) +
    ((G * Au * Q - Gu * Q) * (G * Aw * Q - Gw * Q) -
      (G * Aw * Q - Gw * Q) * (G * Au * Q - Gu * Q)) =
      G * (Duw - Dwu + (Au * Aw - Aw * Au)) * Q := by
  have hc (X : Matrix2) : Q * (G * X) = X := by rw [← mul_assoc, hQG, one_mul]
  simp only [sub_mul, mul_sub, add_mul, mul_add, mul_neg, mul_assoc, hc]
  noncomm_ring

/-- Genuine gauge covariance of actual curvature, valid in every finite-
dimensional real normed coordinate space, for arbitrary (possibly nonflat)
smooth matrix one-form fields and actual smooth SU2-valued gauge functions. -/
theorem matrixFormCurvature_gaugeTransform (A : E → E →L[ℝ] Matrix2) (g : E → SU2)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => (g q : Matrix2))) (p u w : E) :
    matrixFormCurvature (gaugeTransformForm A g) p u w =
      (g p : Matrix2) * matrixFormCurvature A p u w * ((g p)⁻¹ : SU2) := by
  have hsym : (fderiv ℝ (fderiv ℝ (fun q => (g q : Matrix2))) p u) w =
      (fderiv ℝ (fderiv ℝ (fun q => (g q : Matrix2))) p w) u := by
    exact ((hg.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)).eq u w
  have hi : (((g p)⁻¹ : SU2) : Matrix2) * (g p : Matrix2) = 1 := by
    change (((g p)⁻¹ * g p : SU2) : Matrix2) = 1
    simp
  simp only [matrixFormCurvature, gaugeTransformForm_fderiv_apply A g hA hg,
    gaugeTransformForm_apply, su2Inverse_fderiv_apply g hg]
  rw [hsym]
  exact gauge_curvature_algebra _ _ _ _ _ _ _ _ _ hi

/-- Flatness is preserved as a consequence of actual general covariance. -/
theorem matrixFormCurvature_gaugeTransform_zero (A : E → E →L[ℝ] Matrix2) (g : E → SU2)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => (g q : Matrix2)))
    (hflat : ∀ p u w, matrixFormCurvature A p u w = 0) (p u w : E) :
    matrixFormCurvature (gaugeTransformForm A g) p u w = 0 := by
  rw [matrixFormCurvature_gaugeTransform A g hA hg, hflat]
  simp

end KnotHolonomy.Dots.Development.GaugeGeometry
