import KnotHolonomy.Dots.Development.GaugeGeometry.Curvature

/-!
# Local gauge calculus in arbitrary finite-dimensional real coordinates

These are operations on the existing actual Matrix2 and SU2 values, with plain
SU2-valued functions as gauges. No replacement group, connection structure,
or exterior model is introduced. All derivatives use the elementwise matrix
norm. Plane specialization is proved against the accepted boundary formula.
-/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real directional differentiation in any actual normed coordinate space. -/
theorem matrix_hasDerivAt_coordinateLine {f : E → Matrix2} {p w : E}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s : ℝ => f (p + s • w)) (fderiv ℝ f p w) 0 := by
  have hl : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hf0 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  simpa only [boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology,
    Function.comp_def] using hf0.comp_hasDerivAt 0 hl

/-- Matrix multiplication is differentiable in the frozen elementwise norm,
for arbitrary coordinate dimension. -/
theorem matrix_differentiableAt_mul {f h : E → Matrix2} {p : E}
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) :
    DifferentiableAt ℝ (fun q => f q * h q) p := by
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro j
  have h0 := (differentiableAt_pi.mp (differentiableAt_pi.mp hf i) 0).mul
    (differentiableAt_pi.mp (differentiableAt_pi.mp hh 0) j)
  have h1 := (differentiableAt_pi.mp (differentiableAt_pi.mp hf i) 1).mul
    (differentiableAt_pi.mp (differentiableAt_pi.mp hh 1) j)
  convert h0.add h1 using 1
  funext q
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]

/-- The genuine directional product rule in the elementwise norm. -/
theorem matrix_fderiv_mul_apply {f h : E → Matrix2} {p u : E}
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) :
    fderiv ℝ (fun q => f q * h q) p u =
      fderiv ℝ f p u * h p + f p * fderiv ℝ h p u := by
  have hleft := matrix_hasDerivAt_coordinateLine (w := u) (matrix_differentiableAt_mul hf hh)
  have hright := matrix_hasDerivAt_mul (matrix_hasDerivAt_coordinateLine (w := u) hf)
    (matrix_hasDerivAt_coordinateLine (w := u) hh)
  simpa only [zero_smul, add_zero] using hleft.unique hright

/-- Smooth matrix multiplication in arbitrary real coordinates. -/
theorem matrix_contDiff_mul_coordinates {f h : E → Matrix2} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun q => f q * h q) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have h0 := ((contDiff_pi.mp (contDiff_pi.mp hf i)) 0).mul
    ((contDiff_pi.mp (contDiff_pi.mp hh 0)) j)
  have h1 := ((contDiff_pi.mp (contDiff_pi.mp hf i)) 1).mul
    ((contDiff_pi.mp (contDiff_pi.mp hh 1)) j)
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply] using h0.add h1

/-- Actual special-unitary inverse is smooth because it is conjugate transpose. -/
theorem su2Inverse_contDiff (g : E → SU2) {n : WithTop ℕ∞}
    (hg : ContDiff ℝ n (fun q => (g q : Matrix2))) :
    ContDiff ℝ n (fun q => (((g q)⁻¹ : SU2) : Matrix2)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact Complex.conjCLE.contDiff.comp ((contDiff_pi.mp (contDiff_pi.mp hg j)) i)

/-- The actual first derivative of the inverse, derived by differentiating the
actual group identity. No formal inverse derivative is supplied as input. -/
theorem su2Inverse_fderiv_apply (g : E → SU2)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => (g q : Matrix2))) (p u : E) :
    fderiv ℝ (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p u =
      -(((g p)⁻¹ : SU2) * fderiv ℝ (fun q => (g q : Matrix2)) p u * ((g p)⁻¹ : SU2)) := by
  have hprod := matrix_fderiv_mul_apply (u := u)
    ((hg.differentiable (by simp)) p) (((su2Inverse_contDiff g hg).differentiable (by simp)) p)
  have heq : (fun q => (g q : Matrix2) * ((g q)⁻¹ : SU2)) = fun _ => (1 : Matrix2) := by
    funext q
    change ((g q * (g q)⁻¹ : SU2) : Matrix2) = 1
    simp
  rw [heq, fderiv_const_apply] at hprod
  have hi : (((g p)⁻¹ : SU2) : Matrix2) * (g p : Matrix2) = 1 := by
    change (((g p)⁻¹ * g p : SU2) : Matrix2) = 1
    simp
  have hmul := congrArg (fun M : Matrix2 => (((g p)⁻¹ : SU2) : Matrix2) * M) hprod.symm
  have hz : (((g p)⁻¹ : SU2) : Matrix2) * fderiv ℝ (fun q => (g q : Matrix2)) p u *
      ((g p)⁻¹ : SU2) + fderiv ℝ (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p u = 0 := by
    simpa only [mul_add, ← mul_assoc, hi, one_mul, map_zero, zero_apply, mul_zero] using hmul
  exact eq_neg_of_add_eq_zero_right hz

/-- Differentiate a coefficient of an actual continuous-linear one-form field. -/
theorem form_coefficient_fderiv_apply (A : E → E →L[ℝ] Matrix2) {p u w : E}
    (hA : DifferentiableAt ℝ A p) :
    fderiv ℝ (fun q => A q w) p u = (fderiv ℝ A p u) w := by
  have h := congrArg (fun L : E →L[ℝ] Matrix2 => L u)
    (hA.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] using h

/-- The derivative of an actual smooth gauge has genuine su(2) right
logarithmic derivative, independently of coordinate dimension. -/
theorem su2_logDerivative_mem_coordinates (g : E → SU2) {p u : E}
    (hg : DifferentiableAt ℝ (fun q => (g q : Matrix2)) p) :
    fderiv ℝ (fun q => (g q : Matrix2)) p u * ((g p)⁻¹ : SU2) ∈ su2 := by
  have hd := matrix_hasDerivAt_coordinateLine (w := u) hg
  simpa only [zero_smul, add_zero] using
    su2_curve_logDerivative_mem (fun s => g (p + s • u)) hd

variable [FiniteDimensional ℝ E]

/-- Gauge transformation as an operation on actual continuous-linear form
fields. The gauge is a plain function into the existing SU2 group. -/
def gaugeTransformForm (A : E → E →L[ℝ] Matrix2) (g : E → SU2) (p : E) :
    E →L[ℝ] Matrix2 := LinearMap.toContinuousLinearMap {
  toFun w := (g p : Matrix2) * A p w * ((g p)⁻¹ : SU2) -
    fderiv ℝ (fun q => (g q : Matrix2)) p w * ((g p)⁻¹ : SU2)
  map_add' := by
    intro u w
    simp only [map_add, mul_add, add_mul]
    abel
  map_smul' := by
    intro r w
    simp only [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub,
      RingHom.id_apply] }

@[simp] theorem gaugeTransformForm_apply (A : E → E →L[ℝ] Matrix2) (g : E → SU2) (p w : E) :
    gaugeTransformForm A g p w = (g p : Matrix2) * A p w * ((g p)⁻¹ : SU2) -
      fderiv ℝ (fun q => (g q : Matrix2)) p w * ((g p)⁻¹ : SU2) := rfl

/-- A gauge transformation preserves actual su(2) range. -/
theorem gaugeTransformForm_mem_su2 (A : E → E →L[ℝ] Matrix2) (g : E → SU2) (p w : E)
    (hA : A p w ∈ su2) (hg : DifferentiableAt ℝ (fun q => (g q : Matrix2)) p) :
    gaugeTransformForm A g p w ∈ su2 := by
  exact su2.sub_mem (su2_conjugation_mem (g p) hA) (su2_logDerivative_mem_coordinates g hg)

/-- Smoothness of the entire actual transformed CLM field. -/
theorem gaugeTransformForm_contDiff (A : E → E →L[ℝ] Matrix2) (g : E → SU2)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => (g q : Matrix2))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaugeTransformForm A g) := by
  apply contDiff_clm_apply_iff.mpr
  intro w
  have hcoeff := hA.clm_apply (contDiff_const (c := w))
  have hi := su2Inverse_contDiff g hg
  have hd := (hg.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply
    (contDiff_const (c := w))
  exact (matrix_contDiff_mul_coordinates (matrix_contDiff_mul_coordinates hg hcoeff) hi).sub
    (matrix_contDiff_mul_coordinates hd hi)

/-- Actual curvature of a matrix form, with both derivative slots explicit. -/
def matrixFormCurvature (A : E → E →L[ℝ] Matrix2) (p u w : E) : Matrix2 :=
  (fderiv ℝ A p u) w - (fderiv ℝ A p w) u + (A p u * A p w - A p w * A p u)

end Coordinates

attribute [local instance] boundaryPlaneAddCommGroup boundaryPlaneModule boundaryPlaneTopology

/-- The general operation is exactly the previously accepted plane connection,
not a parallel substitute. -/
theorem gaugeTransformForm_constantConnection (ω v : ℝ) (g : PeriodicGauge) :
    gaugeTransformForm (connectionField ω v) g.val = boundaryGaugeConnectionForm ω v g := by
  funext p
  apply ContinuousLinearMap.ext
  intro w
  rfl

/-- Curvature specializes literally to the sealed boundary curvature. -/
theorem matrixFormCurvature_boundary (ω v : ℝ) (g : PeriodicGauge) (p u w : Plane) :
    matrixFormCurvature (boundaryGaugeConnectionForm ω v g) p u w =
      boundaryGaugeCurvature ω v g p u w := rfl

end KnotHolonomy.Dots.Development.GaugeGeometry
