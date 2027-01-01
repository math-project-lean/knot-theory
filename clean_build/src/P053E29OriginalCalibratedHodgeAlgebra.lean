import P037CalibratedHodge
import KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
/-! The actual positive-calibration inverse-Gram Hodge is involutive.
The proof uses the literal six coefficient pullback, its determinant
identity, and positivity of the original Gram matrix. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039CalibratedHodge
open P037Hodge P026Hodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
universe u v
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem calibratedCoefficients_twice (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : G.transpose = G) (hpos : 0 < G.det) (c : Fin 6 → W) :
    calibratedCoefficients G 1 (calibratedCoefficients G 1 c) = c := by
  have hi : (G⁻¹).transpose = G⁻¹ := by rw [Matrix.transpose_nonsing_inv,hsym]
  have hmid := actualTwoFormCoefficientPullback_hodge_transpose G⁻¹ c
  rw [hi] at hmid
  unfold calibratedCoefficients
  simp only [one_mul]
  rw [actualTwoFormCoefficientPullback_smul]
  funext k
  change Real.sqrt G.det • (Real.sqrt G.det •
    actualTwoFormCoefficientHodge
      (actualTwoFormCoefficientPullback G⁻¹
        (actualTwoFormCoefficientHodge (actualTwoFormCoefficientPullback G⁻¹ c))) k) = c k
  rw [hmid]
  change Real.sqrt G.det • (Real.sqrt G.det •
    ((G⁻¹).det • actualTwoFormCoefficientHodge (actualTwoFormCoefficientHodge c) k)) = c k
  rw [actualTwoFormCoefficientHodge_twice,smul_smul,smul_smul,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  have hfactor : Real.sqrt G.det * (Real.sqrt G.det * G.det⁻¹) = 1 := by
    rw [←mul_assoc,←pow_two,Real.sq_sqrt hpos.le,mul_inv_cancel₀ hpos.ne']
  rw [mul_assoc,hfactor,one_smul]

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem calibratedHodge_twice (b : Module.Basis (Fin 4) ℝ X)
    (g : X →L[ℝ] X →L[ℝ] ℝ)
    (hsym : ∀ u v, g u v = g v u)
    (hpos : ∀ u : X, u ≠ 0 → 0 < g u u)
    (T : X [⋀^Fin 2]→L[ℝ] W) :
    calibratedHodge b g 1 (calibratedHodge b g 1 T) = T := by
  apply actualTwoFormFrameCoefficient_injective b
  rw [calibratedHodge_coefficients,calibratedHodge_coefficients]
  apply calibratedCoefficients_twice
  · ext i j
    simp only [metricGram,Matrix.transpose_apply,LinearMap.BilinForm.toMatrix_apply]
    change g (b j) (b i) = g (b i) (b j)
    exact hsym (b j) (b i)
  · have he : metricGram b g =
        KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram b g := by
      ext i j
      simp only [metricGram,LinearMap.BilinForm.toMatrix_apply,
        KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram]
      rfl
    rw [he]
    exact KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram_det_pos
      b g hsym hpos

#print axioms calibratedCoefficients_twice
#print axioms calibratedHodge_twice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039CalibratedHodge
