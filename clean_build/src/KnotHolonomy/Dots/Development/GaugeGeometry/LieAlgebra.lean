import KnotHolonomy.Dots.Development.BoundaryTransport.GaugeDifferential
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The genuine su(2) range of the accepted gauge-transformed boundary connection

The Lie algebra, group, gauge, and connection in this file are the existing
actual matrix objects. Tangency is obtained by differentiating the actual
unitarity and determinant equations of an SU(2)-valued curve. The matrix norm
is the frozen elementwise norm, with the accepted norm-projection adapters.
The result concerns the boundary plane and its periodic coefficients; no
smooth exterior connection or preferred peripheral identification is asserted.
-/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] boundaryPlaneAddCommGroup boundaryPlaneModule boundaryPlaneTopology
attribute [local instance] LieRing.ofAssociativeRing

/-- Entrywise real differentiation commutes with the actual conjugate transpose. -/
theorem matrix_hasDerivAt_conjTranspose {f : ℝ → Matrix2} {df : Matrix2} {t : ℝ}
    (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => (f s)ᴴ) dfᴴ t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf j) i).star

/-- The derivative of an actual SU(2) curve through the identity is in the
existing skew-Hermitian trace-zero Lie algebra. Neither property is assumed
of its derivative. -/
theorem su2_curve_derivative_mem_of_identity (G : ℝ → SU2) {dG : Matrix2} {t : ℝ}
    (hG : HasDerivAt (fun s => (G s : Matrix2)) dG t) (hidentity : G t = 1) :
    dG ∈ su2 := by
  have hmatrix : (G t : Matrix2) = 1 := congrArg (fun U : SU2 => (U : Matrix2)) hidentity
  constructor
  · have hp := matrix_hasDerivAt_mul hG (matrix_hasDerivAt_conjTranspose hG)
    have hu : (fun s => (G s : Matrix2) * (G s : Matrix2)ᴴ) = fun _ => (1 : Matrix2) := by
      funext s
      exact (G s).property.1.2
    rw [hu] at hp
    have hz := hp.unique (hasDerivAt_const t (1 : Matrix2))
    simp only [hmatrix, Matrix.conjTranspose_one, mul_one, one_mul] at hz
    exact eq_neg_of_add_eq_zero_right hz
  · have h00 := hasDerivAt_pi.mp (hasDerivAt_pi.mp hG 0) 0
    have h01 := hasDerivAt_pi.mp (hasDerivAt_pi.mp hG 0) 1
    have h10 := hasDerivAt_pi.mp (hasDerivAt_pi.mp hG 1) 0
    have h11 := hasDerivAt_pi.mp (hasDerivAt_pi.mp hG 1) 1
    have hd := (h00.mul h11).sub (h01.mul h10)
    have hdet : (fun s => (G s : Matrix2) 0 0 * (G s : Matrix2) 1 1 -
        (G s : Matrix2) 0 1 * (G s : Matrix2) 1 0) = fun _ => (1 : ℂ) := by
      funext s
      have hs : Matrix.det (G s : Matrix2) = 1 := (G s).property.2
      simpa only [Matrix.det_fin_two] using hs
    change HasDerivAt (fun s => (G s : Matrix2) 0 0 * (G s : Matrix2) 1 1 -
      (G s : Matrix2) 0 1 * (G s : Matrix2) 1 0) _ t at hd
    rw [hdet] at hd
    have hz := hd.unique (hasDerivAt_const t (1 : ℂ))
    simpa [hmatrix, Matrix.trace, Fin.sum_univ_two] using hz

/-- Right logarithmic derivatives of actual SU(2) curves have genuine su(2)
range. Right translation reduces this to tangency at the identity. -/
theorem su2_curve_logDerivative_mem (G : ℝ → SU2) {dG : Matrix2} {t : ℝ}
    (hG : HasDerivAt (fun s => (G s : Matrix2)) dG t) :
    dG * ((G t)⁻¹ : SU2) ∈ su2 := by
  have hp := matrix_hasDerivAt_mul hG (hasDerivAt_const t (((G t)⁻¹ : SU2) : Matrix2))
  have htranslated : HasDerivAt (fun s => ((G s * (G t)⁻¹ : SU2) : Matrix2))
      (dG * ((G t)⁻¹ : SU2)) t := by
    simpa only [Submonoid.coe_mul, mul_zero, add_zero] using hp
  exact su2_curve_derivative_mem_of_identity (fun s => G s * (G t)⁻¹) htranslated
    (mul_inv_cancel (G t))

/-- Conjugation by the actual special-unitary group preserves the fixed su(2). -/
theorem su2_conjugation_mem (G : SU2) {A : Matrix2} (hA : A ∈ su2) :
    (G : Matrix2) * A * (G⁻¹ : SU2) ∈ su2 := by
  constructor
  · change (((G : Matrix2) * A) * (G : Matrix2)ᴴ)ᴴ =
      -(((G : Matrix2) * A) * (G : Matrix2)ᴴ)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.1,
      mul_neg, neg_mul, mul_assoc]
  · rw [Matrix.trace_mul_cycle]
    have hi : ((G⁻¹ : SU2) : Matrix2) * G = 1 := by
      change ((G⁻¹ * G : SU2) : Matrix2) = 1
      simp
    rw [hi, one_mul, hA.2]

/-- The actual derivative term in the accepted gauge formula is su(2)-valued. -/
theorem gauge_logDerivative_mem (g : PeriodicGauge) (p w : Plane)
    (hg : DifferentiableAt ℝ (gaugeMatrix g) p) :
    fderiv ℝ (gaugeMatrix g) p w * gaugeInverseMatrix g p ∈ su2 := by
  have hl : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa only [boundaryPlaneAddCommGroup, boundaryPlaneModule, boundaryPlaneTopology,
      one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hd : HasDerivAt (fun s : ℝ => gaugeMatrix g (p + s • w))
      (fderiv ℝ (gaugeMatrix g) p w) 0 := by
    have hg0 : HasFDerivAt (gaugeMatrix g) (fderiv ℝ (gaugeMatrix g) p) (p + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hg.hasFDerivAt
    simpa only [boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology,
      Function.comp_def] using hg0.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, gaugeMatrix, gaugeInverseMatrix] using
    su2_curve_logDerivative_mem (fun s => g.val (p + s • w)) hd

/-- The already defined gauge-transformed connection is genuinely su(2)-valued,
under actual pointwise differentiability of the gauge matrix. -/
theorem boundaryGaugeConnection_mem_su2 (ω v : ℝ) (g : PeriodicGauge) (p w : Plane)
    (hg : DifferentiableAt ℝ (gaugeMatrix g) p) :
    boundaryGaugeConnection ω v g p w ∈ su2 := by
  exact su2.sub_mem (su2_conjugation_mem (g.val p) (constantConnection_mem_su2 ω v w))
    (gauge_logDerivative_mem g p w hg)

/-- Upgrade fixed-tangent smoothness to smoothness of the accepted actual
continuous-linear one-form field, using finite dimensionality of its tangent space. -/
theorem boundaryGaugeConnectionForm_contDiff (ω v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeMatrix g)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (boundaryGaugeConnectionForm ω v g) := by
  exact contDiff_clm_apply_iff.mpr (fun w => boundaryGaugeConnection_contDiff ω v g hg w)

end KnotHolonomy.Dots.Development.GaugeGeometry
