import KnotHolonomy.Dots.Development.GaugeGeometry.GaugeCurvature

/-!
# Actual adjoint covariant differentiation and gauge covariance

The connection field, matrix Lie algebra and gauge group are unchanged.
The adjoint derivative uses the actual Frechet derivative and commutator.
Gauge covariance is derived from the actual product and inverse derivatives.
The su2 range theorem differentiates its actual linear defining equations.
-/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugation of an actual matrix section by an actual SU2-valued gauge. -/
def adjointGaugeField (Φ : E → Matrix2) (g : E → SU2) (p : E) : Matrix2 :=
  (g p : Matrix2) * Φ p * ((g p)⁻¹ : SU2)

/-- Actual local adjoint covariant differentiation. -/
def adjointCovariantDerivative (A : E → E →L[ℝ] Matrix2) (Φ : E → Matrix2)
    (p u : E) : Matrix2 :=
  fderiv ℝ Φ p u + (A p u * Φ p - Φ p * A p u)

/-- Smooth actual section conjugation. -/
theorem adjointGaugeField_contDiff (Φ : E → Matrix2) (g : E → SU2) {n : WithTop ℕ∞}
    (hΦ : ContDiff ℝ n Φ) (hg : ContDiff ℝ n (fun q => (g q : Matrix2))) :
    ContDiff ℝ n (adjointGaugeField Φ g) :=
  matrix_contDiff_mul_coordinates (matrix_contDiff_mul_coordinates hg hΦ)
    (su2Inverse_contDiff g hg)

/-- The actual derivative of conjugation, with no derivative witness in its inputs. -/
theorem adjointGaugeField_fderiv_apply (Φ : E → Matrix2) (g : E → SU2) (p u : E)
    (hΦ : DifferentiableAt ℝ Φ p)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => (g q : Matrix2))) :
    fderiv ℝ (adjointGaugeField Φ g) p u =
      (fderiv ℝ (fun q => (g q : Matrix2)) p u * Φ p +
        (g p : Matrix2) * fderiv ℝ Φ p u) * ((g p)⁻¹ : SU2) +
      ((g p : Matrix2) * Φ p) *
        (-(((g p)⁻¹ : SU2) * fderiv ℝ (fun q => (g q : Matrix2)) p u * ((g p)⁻¹ : SU2))) := by
  have hgd := hg.differentiable (by simp)
  have hgi := (su2Inverse_contDiff g hg).differentiable (by simp)
  unfold adjointGaugeField
  rw [matrix_fderiv_mul_apply (matrix_differentiableAt_mul (hgd p) hΦ) (hgi p),
    matrix_fderiv_mul_apply (hgd p) hΦ, su2Inverse_fderiv_apply g hg]

/-- A genuine differentiable su2-valued matrix function has su2-valued
coordinate derivatives, by differentiating skew-adjointness and trace zero. -/
theorem su2_fderiv_mem (Φ : E → Matrix2) (hΦ : ∀ q, Φ q ∈ su2) {p u : E}
    (hd : DifferentiableAt ℝ Φ p) : fderiv ℝ Φ p u ∈ su2 := by
  have hc := matrix_hasDerivAt_coordinateLine (w := u) hd
  constructor
  · have hs := matrix_hasDerivAt_conjTranspose hc
    have heq : (fun s : ℝ => (Φ (p + s • u))ᴴ) = fun s => -(Φ (p + s • u)) := by
      funext s
      exact (hΦ (p + s • u)).1
    rw [heq] at hs
    exact hs.unique hc.neg
  · have h00 := hasDerivAt_pi.mp (hasDerivAt_pi.mp hc 0) 0
    have h11 := hasDerivAt_pi.mp (hasDerivAt_pi.mp hc 1) 1
    have ht := h00.add h11
    have heq : (fun s : ℝ => Φ (p + s • u) 0 0 + Φ (p + s • u) 1 1) = fun _ => (0 : ℂ) := by
      funext s
      simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] using (hΦ (p + s • u)).2
    change HasDerivAt (fun s : ℝ => Φ (p + s • u) 0 0 + Φ (p + s • u) 1 1) _ 0 at ht
    rw [heq] at ht
    simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] using
      ht.unique (hasDerivAt_const 0 (0 : ℂ))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Conjugation preserves actual su2-valued sections. -/
theorem adjointGaugeField_mem_su2 (Φ : E → Matrix2) (g : E → SU2) (p : E)
    (hΦ : Φ p ∈ su2) : adjointGaugeField Φ g p ∈ su2 := su2_conjugation_mem (g p) hΦ

/-- The actual adjoint derivative has su2 range when the section and
connection coefficients do; the derivative membership is proved above. -/
theorem adjointCovariantDerivative_mem_su2 (A : E → E →L[ℝ] Matrix2) (Φ : E → Matrix2)
    (hΦ : ∀ q, Φ q ∈ su2) (p u : E) (hA : A p u ∈ su2)
    (hd : DifferentiableAt ℝ Φ p) : adjointCovariantDerivative A Φ p u ∈ su2 := by
  exact su2.add_mem (su2_fderiv_mem Φ hΦ hd) (su2.lie_mem hA (hΦ p))

/-- Finite noncommutative cancellation for the actual adjoint covariance law. -/
theorem adjoint_covariance_algebra (G Q Gu A Φ dΦ : Matrix2) (hQG : Q * G = 1) :
    (Gu * Φ + G * dΦ) * Q + (G * Φ) * (-(Q * Gu * Q)) +
      ((G * A * Q - Gu * Q) * (G * Φ * Q) -
        (G * Φ * Q) * (G * A * Q - Gu * Q)) =
      G * (dΦ + (A * Φ - Φ * A)) * Q := by
  have hc (X : Matrix2) : Q * (G * X) = X := by rw [← mul_assoc, hQG, one_mul]
  simp only [sub_mul, mul_sub, add_mul, mul_add, mul_neg, mul_assoc, hc]
  noncomm_ring

variable [FiniteDimensional ℝ E]

/-- Gauge covariance of the actual adjoint covariant derivative, for any
coordinate dimension. No regularity or field equation for A is required here. -/
theorem adjointCovariantDerivative_gaugeTransform (A : E → E →L[ℝ] Matrix2)
    (Φ : E → Matrix2) (g : E → SU2) (p u : E)
    (hΦ : DifferentiableAt ℝ Φ p)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => (g q : Matrix2))) :
    adjointCovariantDerivative (gaugeTransformForm A g) (adjointGaugeField Φ g) p u =
      (g p : Matrix2) * adjointCovariantDerivative A Φ p u * ((g p)⁻¹ : SU2) := by
  have hi : (((g p)⁻¹ : SU2) : Matrix2) * (g p : Matrix2) = 1 := by
    change (((g p)⁻¹ * g p : SU2) : Matrix2) = 1
    simp
  simp only [adjointCovariantDerivative, adjointGaugeField_fderiv_apply Φ g p u hΦ hg,
    gaugeTransformForm_apply, adjointGaugeField]
  exact adjoint_covariance_algebra _ _ _ _ _ _ hi

end KnotHolonomy.Dots.Development.GaugeGeometry
