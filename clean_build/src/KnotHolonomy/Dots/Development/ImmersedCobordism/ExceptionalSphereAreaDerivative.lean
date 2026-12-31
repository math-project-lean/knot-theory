import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalCurvatureCoordinates
import KnotHolonomy.Dots.Development.ImmersedCobordism.NorthSphereOrientation

/-! # Actual outward area determinants at every sphere-chart parameter

Both charts are the unchanged actual round-sphere parametrizations. The
orientation statement uses their genuine derivatives, with the outward normal
as the first vector. No Euler or intrinsic integral is inferred here.
-/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def northSphereNumerator (z : ℂ) : BlowupE3 :=
  WithLp.toLp 2 ![2 * z.re, 2 * z.im, 1 - Complex.normSq z]

def northSphereNumeratorDifferential (z : ℂ) : ℂ →L[ℝ] BlowupE3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(2 : ℝ) • Complex.reCLM, (2 : ℝ) • Complex.imCLM,
      -tautologicalNormSqDifferential z])

theorem northSphereNumerator_hasFDerivAt (z : ℂ) :
    HasFDerivAt northSphereNumerator (northSphereNumeratorDifferential z) z := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp z
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.hasFDerivAt.const_smul (2 : ℝ)
  · exact Complex.imCLM.hasFDerivAt.const_smul (2 : ℝ)
  · convert! (hasFDerivAt_const (x := z) (1 : ℝ)).sub (tautologicalNormSq_hasFDerivAt z) using 1
    simp

def northSphereAreaDifferential (z : ℂ) : ℂ →L[ℝ] BlowupE3 :=
  (1 + Complex.normSq z)⁻¹ • northSphereNumeratorDifferential z +
    (tautologicalInverseDenominatorDifferential z).smulRight (northSphereNumerator z)

theorem northSphere_hasFDerivAt_all (z : ℂ) :
    HasFDerivAt (fun w : ℂ => (northSphere w).val) (northSphereAreaDifferential z) z := by
  have h := (tautologicalInverseDenominator_hasFDerivAt z).smul (northSphereNumerator_hasFDerivAt z)
  convert! h using 1
  funext w
  ext i
  fin_cases i <;> simp [northSphere_coordinates, northSphereNumerator, div_eq_mul_inv, mul_comm]

theorem northSphereAreaDifferential_apply (z h : ℂ) :
    northSphereAreaDifferential z h = WithLp.toLp 2 ![
      2 * h.re / (1 + Complex.normSq z) -
        2 * z.re * (2 * (z.re * h.re + z.im * h.im)) / (1 + Complex.normSq z)^2,
      2 * h.im / (1 + Complex.normSq z) -
        2 * z.im * (2 * (z.re * h.re + z.im * h.im)) / (1 + Complex.normSq z)^2,
      -(2 * (z.re * h.re + z.im * h.im)) / (1 + Complex.normSq z) -
        (1 - Complex.normSq z) * (2 * (z.re * h.re + z.im * h.im)) / (1 + Complex.normSq z)^2] := by
  ext i
  fin_cases i <;>
    simp [northSphereAreaDifferential, northSphereNumeratorDifferential, northSphereNumerator,
      tautologicalInverseDenominatorDifferential, tautologicalNormSqDifferential, div_eq_mul_inv] <;> ring

/-- Literal outward-normal-first determinant, for arbitrary two tangent directions. -/
theorem northSphere_outward_area_det (z v w : ℂ) :
    Matrix.det (fun i j : Fin 3 =>
      (![(northSphere z).val,
        fderiv ℝ (fun a : ℂ => (northSphere a).val) z v,
        fderiv ℝ (fun a : ℂ => (northSphere a).val) z w] j) i) =
      4 * (v.re * w.im - v.im * w.re) / (1 + Complex.normSq z)^2 := by
  rw [(northSphere_hasFDerivAt_all z).fderiv]
  simp only [Matrix.det_fin_three, northSphere_coordinates, northSphereAreaDifferential_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [(sphere_chart_denominator_pos z).ne']
  simp only [Complex.normSq_apply]
  ring


end KnotHolonomy.Dots.Development.ImmersedCobordism
