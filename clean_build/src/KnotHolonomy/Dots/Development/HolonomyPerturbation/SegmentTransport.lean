import KnotHolonomy.Dots.Development.HolonomyPerturbation.IntervalGluing

/-! Actual affine reparametrization of the existing constructed Volterra path. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Actual coefficient of the affine segment t ↦ a + h t, in the existing
continuous multiplication-operator Banach space. -/
def matrixSegmentCoefficient (B : C(ℝ, Matrix2)) (a h : ℝ) : MatrixCoefficientPath :=
  ⟨fun t => matrixLeftMultiplication (h • B (a + h * t)),
    by fun_prop⟩

@[simp] theorem matrixSegmentCoefficient_apply (B : C(ℝ, Matrix2)) (a h : ℝ) (t : I)
    (U : Matrix2) : matrixSegmentCoefficient B a h t U = (h • B (a + h * t)) * U := rfl

/-- Genuine operator-norm control after time subdivision. The original elementwise
matrix norm is never silently used as a submultiplicative operator norm. -/
theorem matrixSegmentCoefficient_norm_le (B : C(ℝ, Matrix2)) (a : ℝ) {h C : ℝ}
    (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hB : ∀ t ∈ Icc a (a + h), ‖matrixLeftMultiplication (B t)‖ ≤ C) :
    ‖matrixSegmentCoefficient B a h‖ ≤ h * C := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hh hC)).mpr
  intro t
  change ‖matrixLeftMultiplication (h • B (a + h * t))‖ ≤ h * C
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  apply mul_le_mul_of_nonneg_left (hB _ ?_) hh
  exact ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩

/-- The actual small-segment solution, with no ODE supplied as data. -/
def matrixSegmentTransport (B : C(ℝ, Matrix2)) (a h : ℝ) (t : ℝ) : Matrix2 :=
  matrixTimeExtend (matrixVolterraSolution (matrixSegmentCoefficient B a h)) ((t - a) / h)

@[simp] theorem matrixSegmentTransport_initial (B : C(ℝ, Matrix2)) (a h : ℝ)
    (hsmall : ‖matrixSegmentCoefficient B a h‖ < 1) :
    matrixSegmentTransport B a h a = 1 := by
  simp only [matrixSegmentTransport, sub_self, zero_div]
  convert matrixVolterraSolution_initial (matrixSegmentCoefficient B a h) hsmall using 1
  exact matrixTimeExtend_coe _ (0 : I)

/-- Actual affine rescaling gives the original matrix ODE throughout the closed
subinterval, including both one-sided endpoint derivatives. -/
theorem matrixSegmentTransport_hasDerivWithinAt (B : C(ℝ, Matrix2)) (a : ℝ) {h : ℝ}
    (hh : 0 < h) (hsmall : ‖matrixSegmentCoefficient B a h‖ < 1)
    {t : ℝ} (ht : t ∈ Icc a (a + h)) :
    HasDerivWithinAt (matrixSegmentTransport B a h)
      (-(B t * matrixSegmentTransport B a h t)) (Icc a (a + h)) t := by
  have hmap : MapsTo (fun s : ℝ => (s - a) / h) (Icc a (a + h)) (Icc 0 1) := by
    intro s hs
    exact ⟨div_nonneg (sub_nonneg.mpr hs.1) hh.le,
      (div_le_one hh).mpr (by linarith [hs.2])⟩
  have hx := hmap ht
  have hv := matrixVolterraSolution_hasDerivWithinAt (matrixSegmentCoefficient B a h) hsmall hx
  have hr : HasDerivWithinAt (fun s : ℝ => (s - a) / h) (1 / h) (Icc a (a + h)) t := by
    simpa only [one_div, id_eq] using! (((hasDerivAt_id t).sub_const a).div_const h).hasDerivWithinAt
  have hc := hv.scomp t hr hmap
  apply hc.congr_deriv
  simp only [matrixSegmentCoefficient_apply, projIcc_of_mem zero_le_one hx]
  have he : a + h * ((t - a) / h) = t := by field_simp; ring
  change (1 / h) • (-((h • B (a + h * ((t - a) / h))) *
    matrixSegmentTransport B a h t)) = -(B t * matrixSegmentTransport B a h t)
  rw [he, Matrix.smul_mul, smul_neg, smul_smul, one_div, inv_mul_cancel₀ hh.ne', one_smul]

/-- The original su2 range forces the constructed actual segment into full SU2. -/
theorem matrixSegmentTransport_mem_SU2 (B : C(ℝ, Matrix2)) (a : ℝ) {h : ℝ}
    (hh : 0 < h) (hsmall : ‖matrixSegmentCoefficient B a h‖ < 1)
    (hB : ∀ t ∈ Icc a (a + h), B t ∈ su2)
    {t : ℝ} (ht : t ∈ Icc a (a + h)) : matrixSegmentTransport B a h t ∈ SU2 := by
  exact matrix_parallelODE_mem_SU2 (convex_Icc a (a + h)) B
    (matrixSegmentTransport B a h) hB
    (fun _ hs => matrixSegmentTransport_hasDerivWithinAt B a hh hsmall hs)
    ⟨le_rfl, le_add_of_nonneg_right hh.le⟩
    (matrixSegmentTransport_initial B a h hsmall) ht

end KnotHolonomy.Dots.Development.HolonomyPerturbation
