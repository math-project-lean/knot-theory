import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTensorInverse

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The physical Gram matrix in ONE frozen normal frame is the full-cover
matrix P^t G(z) P. Its inverse is exactly the already used trace matrix
Q G(z)^(-1) Q^t. Positivity of its first diagonal coefficient follows
from the original full-cover metric and the nonzero frozen basis vector.
No regularity of a varying chosen physical metric frame is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualNormalFrozenGram
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeNormalCoverTangentBasis
open NativeNormalCoverMetricRegularity NativeNormalCoverMetricGram
open KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open KnotHolonomy.ContractRevision20261029.ActualFrozenTwoTensorTrace
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTensorInverse

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def actualNormalFrozenGram (s : Completion.Surface disk) (z0 z : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (nativeNormalFrozenFrameMatrix S s z0)ᵀ * nativeNormalCoverGram S s z *
    nativeNormalFrozenFrameMatrix S s z0

private theorem matrix_gram_apply (P G : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (Pᵀ * G * P) i j = ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) * G a b := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actualNormalFrozenGram_cover_apply
    (s : Completion.Surface disk) (z0 z : Model 4) (i j : Fin 4) :
    actualNormalFrozenGram S s z0 z i j =
      actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z
        (normalFrozenCoverFrame S s z0 i) (normalFrozenCoverFrame S s z0 j) := by
  rw [actualNormalFrozenGram,matrix_gram_apply]
  simp only [normalFrozenCoverFrame,fixedMatrixFrame,map_sum,map_smul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (_ * _) * actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z
      (EuclideanSpace.basisFun (Fin 4) ℝ a) (EuclideanSpace.basisFun (Fin 4) ℝ b) = _
  ring

/-- This coefficient is positive on the entire full model, including
the axis. The freezing point belongs to the original source. -/
theorem actualNormalFrozenGram_zero_pos
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : Model 4) : 0 < actualNormalFrozenGram S s z0 z 0 0 := by
  rw [actualNormalFrozenGram_cover_apply]
  apply actualCoverMetricTensor_positive
  simpa only [actualNormalFrozenCoverBasis_apply] using
    (actualNormalFrozenCoverBasis S s z0 hz0).ne_zero 0

include hS in
theorem actualNormalFrozenGram_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => actualNormalFrozenGram S s z0 z i j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  simp only [actualNormalFrozenGram,Matrix.mul_apply,Matrix.transpose_apply]
  apply ContDiffOn.sum
  intro b _
  apply ContDiffOn.mul _ contDiffOn_const
  apply ContDiffOn.sum
  intro a _
  apply contDiffOn_const.mul
  exact (actualCoverMetricGram_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) a b).contDiffOn

include hS in
/-- Literal physical Gram identity in the SAME frozen basis. -/
theorem actualNormalFrozenGram_physical
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    (actualMetricBilinear S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z)).toMatrix
        (actualNormalFrozenPhysicalBasis S hS s z0 hz0 z) =
      actualNormalFrozenGram S s z0 z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hbase (a b : Fin 4) :
      S.metricData.metric.tensor (coverPoint nu (S.atlas.charts s).chart z)
        (coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ a))
        (coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ b)) =
      nativeNormalCoverGram S s z.val a b := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a b)
      (actualAtlasCoverTangentBasis_gram S hS s z)
    simpa only [LinearMap.BilinForm.toMatrix_apply,actualAtlasCoverTangentBasis_apply,
      actualMetricBilinear,LinearMap.mk₂_apply,nativeNormalCoverGram] using h
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,actualNormalFrozenPhysicalBasis_apply,
    actualNormalFrozenPhysicalBasis_apply,normalFrozenPhysicalFrame_eq,
    normalFrozenPhysicalFrame_eq,actualNormalFrozenGram,matrix_gram_apply]
  change S.metricData.metric.tensor _ _ _ = _
  simp only [fixedMatrixFrame,map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,hbase]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The original trace coefficient matrix is the inverse of the full
frozen Gram matrix, with the original P and Q. -/
theorem actualNormalFrozenGram_inverse
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : Model 4) :
    (actualNormalFrozenGram S s z0 z)⁻¹ = normalFrozenTraceMatrix S s z0 z := by
  let P := nativeNormalFrozenFrameMatrix S s z0
  let Q := nativeNormalFrozenFrameInverse S s z0
  let G := nativeNormalCoverGram S s z
  have hPQ : P * Q = 1 := (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).1
  have hQP : Q * P = 1 := (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).2
  have hG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G
    (isUnit_iff_ne_zero.mpr (actualCoverMetricGram_det_pos nu
      (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z).ne')
  apply Matrix.inv_eq_right_inv
  change (Pᵀ * G * P) * (Q * G⁻¹ * Qᵀ) = 1
  calc
    _ = Pᵀ * (G * (P * Q) * G⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Pᵀ * Qᵀ := by rw [hPQ,Matrix.mul_one,hG,Matrix.mul_one]
    _ = (Q * P)ᵀ := (Matrix.transpose_mul Q P).symm
    _ = 1 := by rw [hQP,Matrix.transpose_one]

#print axioms actualNormalFrozenGram_cover_apply
#print axioms actualNormalFrozenGram_zero_pos
#print axioms actualNormalFrozenGram_contDiffOn
#print axioms actualNormalFrozenGram_physical
#print axioms actualNormalFrozenGram_inverse
end KnotHolonomy.ContractRevision20261030.ActualNormalFrozenGram
end
