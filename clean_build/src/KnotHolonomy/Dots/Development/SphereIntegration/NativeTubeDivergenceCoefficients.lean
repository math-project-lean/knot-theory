import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeDivergenceTrace
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameBracket

/-! Exact ordinary native tube divergence coefficients, proved from genuine frame brackets and volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold
open scoped Manifold ContDiff Matrix
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- The two nonzero structure coefficients of the positively ordered native tube frame. -/
def tubeBracketStructure (r : ℝ) (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k l => if j = 1 ∧ k = 2 ∧ l = 2 then -r⁻¹ else
    if j = 2 ∧ k = 1 ∧ l = 2 then r⁻¹ else 0

/-- The actual native bracket matrix has these coefficients in the actual moving basis. -/
theorem nativeTubeFrame_bracket_structure (K : Representative) (nu : ℝ) (z₀ : Circle)
    {p : Complement K} (hp : p ∈ puncturedTube K) (j : Fin 3) :
    frameBracketMatrix (nativeTubeFrameMatrix K nu z₀ p) (nativeTubeFrameMatrixDerivative K nu z₀ p) j =
      tubeBracketStructure ‖(tubeInverse K p).2‖ j * nativeTubeFrameMatrix K nu z₀ p := by
  have h10 : VectorField.mlieBracket (𝓡 3) (nativeTubeConeVectorField K nu 1) (nativeTubeConeVectorField K nu 0) p = 0 := by
    rw [VectorField.mlieBracket_swap_apply, nativeTubeConeVectorField_longitude_radial K nu hp, neg_zero]
  have h20 : VectorField.mlieBracket (𝓡 3) (nativeTubeConeVectorField K nu 2) (nativeTubeConeVectorField K nu 0) p = 0 := by
    rw [VectorField.mlieBracket_swap_apply, nativeTubeConeVectorField_longitude_angular K nu hp, neg_zero]
  have h21 : VectorField.mlieBracket (𝓡 3) (nativeTubeConeVectorField K nu 2) (nativeTubeConeVectorField K nu 1) p =
      ‖(tubeInverse K p).2‖⁻¹ • nativeTubeConeVectorField K nu 2 p := by
    rw [VectorField.mlieBracket_swap_apply, nativeTubeConeVectorField_radial_angular K nu hp, neg_smul, neg_neg]
  ext k l
  rw [nativeTubeFrame_bracket_matrix K nu z₀ hp]
  fin_cases j <;> fin_cases k
  all_goals simp [tubeBracketStructure, Matrix.mul_apply,
    VectorField.mlieBracket_self, nativeTubeConeVectorField_longitude_radial K nu hp,
    nativeTubeConeVectorField_longitude_angular K nu hp, nativeTubeConeVectorField_radial_angular K nu hp,
    h10, h20, h21, nativeTubeFrameMatrix, nativeTubeFrameCoordinates, map_smul]

/-- Ordinary native frame-divergence coefficients: longitude zero, radial inverse radius, angular zero. -/
theorem nativeTubeFrameDivergenceCoefficient_eq (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ < innerRadius K) (j : Fin 3) :
    nativeTubeFrameDivergenceCoefficient K nu z₀ p j = ![0, ‖(tubeInverse K p).2‖⁻¹, 0] j := by
  rw [nativeTubeFrameDivergenceCoefficient_trace K hnu z₀ hp hr,
    nativeTubeFrame_bracket_structure K nu z₀ hp]
  have hCP : nativeTubeFrameMatrix K nu z₀ p * (nativeTubeFrameMatrix K nu z₀ p)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (nativeTubeFrameMatrix_det_ne_zero K hnu z₀ hp hr.le))
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hCP, Matrix.one_mul]
  fin_cases j <;> simp [tubeBracketStructure, Matrix.trace, Fin.sum_univ_three]

end KnotHolonomy.Dots.Development.SphereIntegration
