import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointDerivative

/-!
# Actual covariant-derivative commutator and the adjoint curvature action

All derivatives below are actual real Frechet derivatives of the supplied
smooth fields. The identity connects the already defined local adjoint
operator to the already defined genuine curvature. It is a local coordinate
identity and does not assert a global elliptic complex or a Hodge theorem.
-/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness of the actual adjoint derivative in a fixed coordinate direction. -/
theorem adjointCovariantDerivative_contDiff (A : E → E →L[ℝ] Matrix2) (Φ : E → Matrix2)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (w : E) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => adjointCovariantDerivative A Φ p w) := by
  have hd := (hΦ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply
    (contDiff_const (c := w))
  have hc := hA.clm_apply (contDiff_const (c := w))
  exact hd.add ((matrix_contDiff_mul_coordinates hc hΦ).sub (matrix_contDiff_mul_coordinates hΦ hc))

/-- Differentiate the actual adjoint operator; every term is a genuine first
or second Frechet derivative of the supplied field. -/
theorem adjointCovariantDerivative_fderiv_apply (A : E → E →L[ℝ] Matrix2) (Φ : E → Matrix2)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (p u w : E) :
    fderiv ℝ (fun q => adjointCovariantDerivative A Φ q w) p u =
      (fderiv ℝ (fderiv ℝ Φ) p u) w +
        ((fderiv ℝ A p u) w * Φ p + A p w * fderiv ℝ Φ p u -
          (fderiv ℝ Φ p u * A p w + Φ p * (fderiv ℝ A p u) w)) := by
  have hAd := hA.differentiable (by simp)
  have hAw := (hA.clm_apply (contDiff_const (c := w))).differentiable (by simp)
  have hΦd := hΦ.differentiable (by simp)
  have hDΦ := hΦ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hDΦd := hDΦ.differentiable (by simp)
  have hDΦw := (hDΦ.clm_apply (contDiff_const (c := w))).differentiable (by simp)
  unfold adjointCovariantDerivative
  rw [fderiv_fun_add (hDΦw p)
      ((matrix_differentiableAt_mul (hAw p) (hΦd p)).fun_sub
        (matrix_differentiableAt_mul (hΦd p) (hAw p)))]
  simp only [add_apply]
  rw [fderiv_fun_sub (matrix_differentiableAt_mul (hAw p) (hΦd p))
      (matrix_differentiableAt_mul (hΦd p) (hAw p))]
  simp only [sub_apply]
  rw [matrix_fderiv_mul_apply (hAw p) (hΦd p), matrix_fderiv_mul_apply (hΦd p) (hAw p),
    form_coefficient_fderiv_apply A (hAd p), form_coefficient_fderiv_apply (fderiv ℝ Φ) (hDΦd p)]

/-- The commutator of actual local covariant derivatives is precisely the
adjoint action of the genuine curvature. No integrability equation is assumed. -/
theorem adjointCovariantDerivative_commutator (A : E → E →L[ℝ] Matrix2) (Φ : E → Matrix2)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (p u w : E) :
    adjointCovariantDerivative A (fun q => adjointCovariantDerivative A Φ q w) p u -
      adjointCovariantDerivative A (fun q => adjointCovariantDerivative A Φ q u) p w =
      matrixFormCurvature A p u w * Φ p - Φ p * matrixFormCurvature A p u w := by
  have hsym : (fderiv ℝ (fderiv ℝ Φ) p u) w = (fderiv ℝ (fderiv ℝ Φ) p w) u :=
    ((hΦ.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)).eq u w
  change (fderiv ℝ (fun q => adjointCovariantDerivative A Φ q w) p u +
      (A p u * adjointCovariantDerivative A Φ p w - adjointCovariantDerivative A Φ p w * A p u)) -
    (fderiv ℝ (fun q => adjointCovariantDerivative A Φ q u) p w +
      (A p w * adjointCovariantDerivative A Φ p u - adjointCovariantDerivative A Φ p u * A p w)) = _
  rw [adjointCovariantDerivative_fderiv_apply A Φ hA hΦ p u w,
    adjointCovariantDerivative_fderiv_apply A Φ hA hΦ p w u]
  simp only [adjointCovariantDerivative, matrixFormCurvature]
  rw [hsym]
  noncomm_ring

/-- At an actual zero-curvature point, the actual covariant derivatives
commute. This is the local degree-zero twisted-complex identity. -/
theorem adjointCovariantDerivative_commute_of_flat (A : E → E →L[ℝ] Matrix2) (Φ : E → Matrix2)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) (p u w : E)
    (hflat : matrixFormCurvature A p u w = 0) :
    adjointCovariantDerivative A (fun q => adjointCovariantDerivative A Φ q w) p u =
      adjointCovariantDerivative A (fun q => adjointCovariantDerivative A Φ q u) p w := by
  apply sub_eq_zero.mp
  rw [adjointCovariantDerivative_commutator A Φ hA hΦ, hflat, zero_mul, mul_zero, sub_self]

end KnotHolonomy.Dots.Development.GaugeGeometry
