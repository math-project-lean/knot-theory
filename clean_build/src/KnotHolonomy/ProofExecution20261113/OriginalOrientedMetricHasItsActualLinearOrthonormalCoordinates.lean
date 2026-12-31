import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow bracket)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrientedMetricHasItsActualLinearOrthonormalCoordinates

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem the_original_metric_has_linear_orthonormal_coordinates_of_the_required_orientation :
  ∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (σ : ℝ), G.PosDef → (σ = 1 ∨ σ = -1) →
    ∃ L : E4 ≃L[ℝ] E4,
      let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
      Pᵀ * (G * P) = 1 ∧ 0 < σ * P.det ∧ P.det = LinearMap.det L.toLinearEquiv.toLinearMap := by
  intro G σ hG hσ
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let S := CFC.sqrt G
  let Q := S⁻¹
  have hS₀ := CFC.sqrt_nonneg G
  have hS₂ : S * S = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).2 hG.isUnit
  have hDetUnit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSunit
  have hST : Sᵀ = S := by
    have h := (Matrix.nonneg_iff_posSemidef.mp hS₀).isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQT : Qᵀ = Q := by simp [Q, Matrix.transpose_nonsing_inv, hST]
  have hSQ : S * Q = 1 := Matrix.mul_nonsing_inv S hDetUnit
  have hQS : Q * S = 1 := Matrix.nonsing_inv_mul S hDetUnit
  have hdet : 0 ≤ S.det := (Matrix.nonneg_iff_posSemidef.mp hS₀).det_nonneg
  have hQdet : 0 < Q.det := by
    refine pos_of_mul_pos_right ?_ hdet
    rw [← Matrix.det_mul, hSQ, Matrix.det_one]
    exact zero_lt_one
  have hQG : Qᵀ * (G * Q) = 1 := by
    rw [hQT, ← hS₂, Matrix.mul_assoc S S Q, hSQ, Matrix.mul_one, hQS]
  let d : Fin 4 → ℝ := fun i => if i = 0 then σ else 1
  let D := Matrix.diagonal d
  have hD : Dᵀ * D = 1 := by
    have hd : (fun i => d i * d i) = fun _ => (1 : ℝ) := by
      funext i
      by_cases hi : i = 0
      · simpa only [d, ite_eq_left hi] using hσσ
      · simp [d, hi]
    unfold D
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, hd, Matrix.diagonal_one]
  have hDdet : D.det = σ := by
    unfold D
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [d]
  let A := Q * D
  have hAG : Aᵀ * (G * A) = 1 := by
    unfold A
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc G Q D, Matrix.mul_assoc Dᵀ Qᵀ,
      ← Matrix.mul_assoc Qᵀ (G * Q) D, hQG, Matrix.one_mul, hD]
  have hA : 0 < σ * A.det := by
    unfold A
    rw [Matrix.det_mul, hDdet, mul_comm Q.det σ, ← mul_assoc, hσσ, one_mul]
    exact hQdet
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h => by
    rw [h, mul_zero] at hA
    exact (lt_irrefl _ hA)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L : E4 ≃L[ℝ] E4 := (Matrix.toLinearEquiv b A hu).toContinuousLinearEquiv
  have hm : LinearMap.toMatrix b b L.toLinearEquiv.toLinearMap = A := by
    change LinearMap.toMatrix b b (Matrix.toLin b b A) = A
    exact LinearMap.toMatrix_toLin b b A
  have hb (i : Fin 4) : b i = S4StereographicMetric.basis i := by
    exact EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  refine ⟨L, ?_⟩
  intro P
  have hp : P = A := by
    ext a i
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a i) hm
    change LinearMap.toMatrix b b L.toLinearEquiv.toLinearMap a i = A a i at h
    rw [LinearMap.toMatrix_apply, hb] at h
    unfold b at h
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at h
    exact h
  rw [hp]
  exact ⟨hAG, hA, (congrArg Matrix.det hm).symm.trans (LinearMap.det_toMatrix b _)⟩

end KnotHolonomy.ProofExecution20261113.OriginalOrientedMetricHasItsActualLinearOrthonormalCoordinates
