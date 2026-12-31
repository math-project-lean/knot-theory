import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointCurvature

/-!
# Point-local matrix and adjoint differential calculus

These lemmas retain the existing actual forms, matrices and gauges while
replacing unnecessary global smoothness by genuine point-local regularity.
They are suitable for actual inverse-chart domains and do not assume smooth
extensions outside those domains. Curvature uses the existing formula.
-/
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Point-local smoothness of actual matrix multiplication in the fixed norm. -/
theorem matrix_contDiffAt_mul_coordinates {f h : E → Matrix2} {p : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f p) (hh : ContDiffAt ℝ n h p) :
    ContDiffAt ℝ n (fun q => f q * h q) p := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have h0 := ((contDiffAt_pi.mp (contDiffAt_pi.mp hf i)) 0).mul
    ((contDiffAt_pi.mp (contDiffAt_pi.mp hh 0)) j)
  have h1 := ((contDiffAt_pi.mp (contDiffAt_pi.mp hf i)) 1).mul
    ((contDiffAt_pi.mp (contDiffAt_pi.mp hh 1)) j)
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply] using h0.add h1

/-- Actual SU2 inverse preserves point-local regularity of every finite or
infinite order, without assuming a globally smooth gauge extension. -/
theorem su2Inverse_contDiffAt (g : E → SU2) {p : E} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n (fun q => (g q : Matrix2)) p) :
    ContDiffAt ℝ n (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact Complex.conjCLE.contDiff.contDiffAt.comp p ((contDiffAt_pi.mp (contDiffAt_pi.mp hg j)) i)

/-- Local C¹ coefficients and C² sections give a genuine local C¹ adjoint
derivative in any fixed direction. -/
theorem adjointCovariantDerivative_contDiffAt_one (A : E → E →L[ℝ] Matrix2)
    (Φ : E → Matrix2) {p : E} (hA : ContDiffAt ℝ 1 A p) (hΦ : ContDiffAt ℝ 2 Φ p) (w : E) :
    ContDiffAt ℝ 1 (fun q => adjointCovariantDerivative A Φ q w) p := by
  have hd := (hΦ.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := w))
  have hc := hA.clm_apply (contDiffAt_const (c := w))
  have hs := hΦ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  exact hd.add ((matrix_contDiffAt_mul_coordinates hc hs).sub (matrix_contDiffAt_mul_coordinates hs hc))

/-- The actual first derivative of the adjoint derivative needs only
pointwise differentiability of A and actual C² regularity of the section. -/
theorem adjointCovariantDerivative_fderiv_apply_at (A : E → E →L[ℝ] Matrix2)
    (Φ : E → Matrix2) (p u w : E) (hA : DifferentiableAt ℝ A p)
    (hΦ : ContDiffAt ℝ 2 Φ p) :
    fderiv ℝ (fun q => adjointCovariantDerivative A Φ q w) p u =
      (fderiv ℝ (fderiv ℝ Φ) p u) w +
        ((fderiv ℝ A p u) w * Φ p + A p w * fderiv ℝ Φ p u -
          (fderiv ℝ Φ p u * A p w + Φ p * (fderiv ℝ A p u) w)) := by
  have hAc := hA.clm_apply (differentiableAt_const w)
  have hs := hΦ.differentiableAt (by norm_num)
  have hD := hΦ.fderiv_right (m := 1) (by norm_num)
  have hDd := hD.differentiableAt (by norm_num)
  have hDw := hDd.clm_apply (differentiableAt_const w)
  unfold adjointCovariantDerivative
  rw [fderiv_fun_add hDw
    ((matrix_differentiableAt_mul hAc hs).fun_sub (matrix_differentiableAt_mul hs hAc))]
  simp only [add_apply]
  rw [fderiv_fun_sub (matrix_differentiableAt_mul hAc hs) (matrix_differentiableAt_mul hs hAc)]
  simp only [sub_apply]
  rw [matrix_fderiv_mul_apply hAc hs, matrix_fderiv_mul_apply hs hAc,
    form_coefficient_fderiv_apply A hA, form_coefficient_fderiv_apply (fderiv ℝ Φ) hDd]

/-- The actual point-local curvature commutator, with only the regularity
needed at the point and no assumed global extension beyond a chart domain. -/
theorem adjointCovariantDerivative_commutator_at (A : E → E →L[ℝ] Matrix2)
    (Φ : E → Matrix2) (p u w : E) (hA : DifferentiableAt ℝ A p)
    (hΦ : ContDiffAt ℝ 2 Φ p) :
    adjointCovariantDerivative A (fun q => adjointCovariantDerivative A Φ q w) p u -
      adjointCovariantDerivative A (fun q => adjointCovariantDerivative A Φ q u) p w =
      matrixFormCurvature A p u w * Φ p - Φ p * matrixFormCurvature A p u w := by
  have hsym : (fderiv ℝ (fderiv ℝ Φ) p u) w = (fderiv ℝ (fderiv ℝ Φ) p w) u :=
    (hΦ.isSymmSndFDerivAt (by norm_num)).eq u w
  change (fderiv ℝ (fun q => adjointCovariantDerivative A Φ q w) p u +
      (A p u * adjointCovariantDerivative A Φ p w - adjointCovariantDerivative A Φ p w * A p u)) -
    (fderiv ℝ (fun q => adjointCovariantDerivative A Φ q u) p w +
      (A p w * adjointCovariantDerivative A Φ p u - adjointCovariantDerivative A Φ p u * A p w)) = _
  rw [adjointCovariantDerivative_fderiv_apply_at A Φ p u w hA hΦ,
    adjointCovariantDerivative_fderiv_apply_at A Φ p w u hA hΦ]
  simp only [adjointCovariantDerivative, matrixFormCurvature]
  rw [hsym]
  noncomm_ring

/-- The existing actual curvature has su2 range when the actual form does.
The derivative terms are proved to stay in su2 by differentiating its range. -/
theorem matrixFormCurvature_mem_su2_at (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ q v, A q v ∈ su2) (p u w : E) (hd : DifferentiableAt ℝ A p) :
    matrixFormCurvature A p u w ∈ su2 := by
  have hu : (fderiv ℝ A p u) w ∈ su2 := by
    rw [← form_coefficient_fderiv_apply A hd]
    exact su2_fderiv_mem (fun q => A q w) (fun q => hA q w)
      (hd.clm_apply (differentiableAt_const w))
  have hw : (fderiv ℝ A p w) u ∈ su2 := by
    rw [← form_coefficient_fderiv_apply A hd]
    exact su2_fderiv_mem (fun q => A q u) (fun q => hA q u)
      (hd.clm_apply (differentiableAt_const u))
  exact su2.add_mem (su2.sub_mem hu hw) (su2.lie_mem (hA p u) (hA p w))

end KnotHolonomy.Dots.Development.GaugeGeometry
