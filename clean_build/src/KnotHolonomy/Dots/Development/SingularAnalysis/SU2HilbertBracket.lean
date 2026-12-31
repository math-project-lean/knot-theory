import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-!
# Quantitative actual su(2) commutator estimates in the trace Hilbert norm

The literal coordinate commutator yields the exact three-dimensional area identity.
Thus the factor two in the Lie bracket estimate is proved rather than hidden in a
finite-dimensional continuity constant. Both the Hilbert and actual max-norm input
bounds are made explicit for later lower-order connection estimates.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

attribute [local instance] LieRing.ofAssociativeRing
local instance hilbertbracketModule : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

theorem hilbert_norm_sq_coordinates (p : HilbertSU2) :
    ‖p‖ ^ 2 = p.fst ^ 2 + p.snd.re ^ 2 + p.snd.im ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-- The literal real-plus-complex coordinates of the actual commutator. -/
def bracketCoordinates (p q : HilbertSU2) : HilbertSU2 :=
  WithLp.toLp 2 (2 * (p.snd.re * q.snd.im - p.snd.im * q.snd.re),
    (2 : ℂ) * Complex.I * ((p.fst : ℂ) * q.snd - (q.fst : ℂ) * p.snd))

theorem toMatrix_bracketCoordinates (p q : HilbertSU2) :
    toMatrix (bracketCoordinates p q) = toMatrix p * toMatrix q - toMatrix q * toMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [toMatrix_apply, bracketCoordinates, coordinateMatrix, Complex.mul_re, Complex.mul_im] <;> ring

/-- The explicit coordinates agree with the existing actual Lie bracket. -/
theorem adjoint_eq_bracketCoordinates (p q : HilbertSU2) :
    adjoint (toActual p) q = bracketCoordinates p q := by
  apply toActual.injective
  apply Subtype.val_injective
  change toMatrix (adjoint (toActual p) q) = toMatrix (bracketCoordinates p q)
  rw [toMatrix_adjoint, toMatrix_bracketCoordinates, toActual_coe]

/-- Exact area identity for the literal matrix commutator, including its normalization. -/
theorem bracket_norm_sq (p q : HilbertSU2) :
    ‖adjoint (toActual p) q‖ ^ 2 =
      4 * (‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2) := by
  rw [adjoint_eq_bracketCoordinates]
  simp [hilbert_norm_sq_coordinates, bracketCoordinates, WithLp.prod_inner_apply,
    Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

/-- Sharp uniform coefficient bound in the invariant Hilbert norm. -/
theorem norm_adjoint_apply_le (p q : HilbertSU2) :
    ‖adjoint (toActual p) q‖ ≤ 2 * ‖p‖ * ‖q‖ := by
  have hid := bracket_norm_sq p q
  have hp : 0 ≤ 2 * ‖p‖ * ‖q‖ := by positivity
  have hb : ‖adjoint (toActual p) q‖ ^ 2 ≤ (2 * ‖p‖ * ‖q‖) ^ 2 := by
    nlinarith [sq_nonneg (⟪p, q⟫_ℝ)]
  exact (sq_le_sq₀ (norm_nonneg _) hp).mp hb

/-- The corresponding bounded operator estimate has the actual Hilbert coefficient norm. -/
theorem norm_adjoint_le (A : su2) : ‖adjoint A‖ ≤ 2 * ‖toActual.symm A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  simpa using norm_adjoint_apply_le (toActual.symm A) q

/-- Explicit conversion for an actual max-norm su(2) connection coefficient. -/
theorem norm_adjoint_le_actual (A : su2) :
    ‖adjoint A‖ ≤ (2 * Real.sqrt 2) * ‖A‖ := by
  calc
    ‖adjoint A‖ ≤ 2 * ‖toActual.symm A‖ := norm_adjoint_le A
    _ ≤ 2 * (Real.sqrt 2 * ‖A‖) := by
      gcongr
      simpa using norm_le_sqrt_two_mul_actual (toActual.symm A)
    _ = _ := by ring

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
