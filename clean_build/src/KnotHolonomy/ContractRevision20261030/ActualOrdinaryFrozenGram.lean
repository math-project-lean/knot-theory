import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTensorInverse

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the actual frozen ordinary Gram matrix and its inverse, needed to
read the same genuine target dual values as smooth coefficients times
its original local H0 data. Positivity is asserted on the original
chart target only, and no moving frame is assumed orthonormal.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryFrozenGram
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeMetricTraceBasis
open KnotHolonomy.ContractRevision20261029
open ActualFrozenTwoTensorTrace ActualOrdinaryPhysicalFourRows ActualOrdinaryPhysicalTensorInverse
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryFrozenGram
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)ᵀ *
    chartMetric S.metricData.metric q z *
      nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0

def actualOrdinaryFrozenInverseGram
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 *
    (chartMetric S.metricData.metric q z)⁻¹ *
      (nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0)ᵀ

private theorem matrix_gram_apply (P G : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (Pᵀ * G * P) i j = ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) * G a b := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actualOrdinaryFrozenGram_physical
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target) :
    (actualMetricBilinear S.metricData.metric ((extChartAt (𝓡 4) q).symm z)).toMatrix
      (actualOrdinaryFrozenPhysicalBasis S q z0 hz0 z hz) =
        actualOrdinaryFrozenGram S q z0 z := by
  have hbase (a b : Fin 4) :
      S.metricData.metric.tensor ((extChartAt (𝓡 4) q).symm z)
        (chartFrame q z a) (chartFrame q z b) = chartMetric S.metricData.metric q z a b := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a b)
      (actualFixedChartTangentBasis_gram S.metricData.metric q z hz)
    simpa only [LinearMap.BilinForm.toMatrix_apply,actualFixedChartTangentBasis_apply,
      actualMetricBilinear,LinearMap.mk₂_apply] using h
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,actualOrdinaryFrozenPhysicalBasis_apply,
    actualOrdinaryFrozenPhysicalBasis_apply,actualOrdinaryFrozenGram,matrix_gram_apply]
  change S.metricData.metric.tensor _ _ _ = _
  simp only [ordinaryFrozenPhysicalFrame,fixedMatrixFrame,map_sum,map_smul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,hbase]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actualOrdinaryFrozenGram_zero_pos
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target) :
    0 < actualOrdinaryFrozenGram S q z0 z 0 0 := by
  rw [←actualOrdinaryFrozenGram_physical S q z0 hz0 z hz,
    LinearMap.BilinForm.toMatrix_apply]
  exact S.metricData.metric.positive _ _
    ((actualOrdinaryFrozenPhysicalBasis S q z0 hz0 z hz).ne_zero 0)

theorem actualOrdinaryFrozenGram_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => actualOrdinaryFrozenGram S q z0 z i j)
      (extChartAt (𝓡 4) q).target := by
  simp only [actualOrdinaryFrozenGram,Matrix.mul_apply,Matrix.transpose_apply]
  apply ContDiffOn.sum
  intro b _
  apply ContDiffOn.mul _ contDiffOn_const
  apply ContDiffOn.sum
  intro a _
  exact contDiffOn_const.mul (S.metricData.metric.coefficients_smooth q a b)

theorem actualOrdinaryFrozenInverseGram_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => actualOrdinaryFrozenInverseGram S q z0 z i j)
      (extChartAt (𝓡 4) q).target := by
  simp only [actualOrdinaryFrozenInverseGram,Matrix.mul_apply,Matrix.transpose_apply]
  apply ContDiffOn.sum
  intro b _
  apply ContDiffOn.mul _ contDiffOn_const
  apply ContDiffOn.sum
  intro a _
  exact contDiffOn_const.mul (ordinaryInverseMetric_contDiffOn S.metricData.metric q a b)

theorem actualOrdinaryFrozenGram_inverse
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target) :
    (actualOrdinaryFrozenGram S q z0 z)⁻¹ = actualOrdinaryFrozenInverseGram S q z0 z := by
  let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  let Q := nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0
  let G := chartMetric S.metricData.metric q z
  have hPQ : P*Q = 1 := (nativeFrozenChartFrame_matrix_inverse
    S.completion S.metricData.metric q z0 hz0).1
  have hQP : Q*P = 1 := (nativeFrozenChartFrame_matrix_inverse
    S.completion S.metricData.metric q z0 hz0).2
  have hG : G*G⁻¹ = 1 := Matrix.mul_nonsing_inv G
    (isUnit_iff_ne_zero.mpr (actualChartMetric_det_pos S.metricData.metric q z hz).ne')
  apply Matrix.inv_eq_right_inv
  change (Pᵀ*G*P)*(Q*G⁻¹*Qᵀ) = 1
  calc
    _ = Pᵀ*(G*(P*Q)*G⁻¹)*Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Pᵀ*Qᵀ := by rw [hPQ,Matrix.mul_one,hG,Matrix.mul_one]
    _ = (Q*P)ᵀ := (Matrix.transpose_mul Q P).symm
    _ = 1 := by rw [hQP,Matrix.transpose_one]

#print axioms actualOrdinaryFrozenGram_physical
#print axioms actualOrdinaryFrozenGram_zero_pos
#print axioms actualOrdinaryFrozenGram_contDiffOn
#print axioms actualOrdinaryFrozenInverseGram_contDiffOn
#print axioms actualOrdinaryFrozenGram_inverse
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryFrozenGram
end
