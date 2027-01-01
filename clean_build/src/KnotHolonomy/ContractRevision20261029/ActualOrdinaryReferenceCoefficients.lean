import KnotHolonomy.ContractRevision20261029.ActualOrdinaryConnectionOperator

set_option synthInstance.maxHeartbeats 300000

/-! Total coordinate expressions for the SAME original reference
connection. On the actual common chart domain they equal the previously
identified native operator. Smoothness and metric skewness are supplied
from the original native connection, before any rough value is chosen. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryConnectionOperator

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryReferenceMatrix (q : ASDGeometry.Complement S.completion) (d : Fin 4)
    (z : Model 4) : AdjointModel →L[ℝ] AdjointModel := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact ∑ input : Fin ASDDomains.coefficientDimension,
    ((ASDDomains.coefficientBasis.coord input).toContinuousLinearMap).smulRight
      (∑ out : Fin ASDDomains.coefficientDimension,
        connectionCoefficient AdjointModel S.nativeAdjoint.val ASDDomains.coefficientBasis
          q d out input z • ASDDomains.coefficientBasis out)

theorem actualOrdinaryReferenceMatrix_basis
    (q : ASDGeometry.Complement S.completion) (d : Fin 4) (z : Model 4)
    (input : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualOrdinaryReferenceMatrix S q d z (ASDDomains.coefficientBasis input) =
      ∑ out : Fin ASDDomains.coefficientDimension,
        connectionCoefficient AdjointModel S.nativeAdjoint.val ASDDomains.coefficientBasis
          q d out input z • ASDDomains.coefficientBasis out := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  simp [actualOrdinaryReferenceMatrix,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply,Finsupp.single_apply]

theorem actualOrdinaryReferenceMatrix_eq_original
    (q : ASDGeometry.Complement S.completion) (d : Fin 4) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    actualOrdinaryReferenceMatrix S q d z = ordinaryReferenceOperator S q z hz d := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have h : (actualOrdinaryReferenceMatrix S q d z).toLinearMap =
      (ordinaryReferenceOperator S q z hz d).toLinearMap := by
    apply ASDDomains.coefficientBasis.ext
    intro input
    change actualOrdinaryReferenceMatrix S q d z (ASDDomains.coefficientBasis input) =
      ordinaryReferenceOperator S q z hz d (ASDDomains.coefficientBasis input)
    rw [actualOrdinaryReferenceMatrix_basis]
    apply ASDDomains.coefficientBasis.repr.injective
    ext out
    rw [ASDDomains.coefficientBasis.repr_sum_self]
    simpa [Module.Basis.repr_self,Finsupp.single_apply] using
      (ordinaryReferenceOperator_repr S q z hz d (ASDDomains.coefficientBasis input) out).symm
  exact ContinuousLinearMap.ext fun X => LinearMap.congr_fun h X

theorem actualOrdinaryReferenceMatrix_contDiffOn
    (q : ASDGeometry.Complement S.completion) (d : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContDiffOn ℝ ∞ (actualOrdinaryReferenceMatrix S q d)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  unfold actualOrdinaryReferenceMatrix
  apply ContDiffOn.sum
  intro input _
  apply contDiffOn_const.smulRight
  apply ContDiffOn.sum
  intro out _
  exact (nativeConnectionCoefficient_contDiffOn AdjointModel S.nativeAdjoint.val
    ASDDomains.coefficientBasis S.nativeAdjoint.property.1 q d out input).smul contDiffOn_const

def actualOrdinaryReferenceCoefficients (q : ASDGeometry.Complement S.completion)
    (z : Model 4) : Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel :=
  ∑ d : Fin 4, (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.coord d).toContinuousLinearMap).smulRight
    (actualOrdinaryReferenceMatrix S q d z)

theorem actualOrdinaryReferenceCoefficients_basis
    (q : ASDGeometry.Complement S.completion) (z : Model 4) (d : Fin 4) :
    actualOrdinaryReferenceCoefficients S q z (EuclideanSpace.basisFun (Fin 4) ℝ d) =
      actualOrdinaryReferenceMatrix S q d z := by
  simp [actualOrdinaryReferenceCoefficients,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply]

theorem actualOrdinaryReferenceCoefficients_contDiffOn
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContDiffOn ℝ ∞ (actualOrdinaryReferenceCoefficients S q)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  unfold actualOrdinaryReferenceCoefficients
  apply ContDiffOn.sum
  intro d _
  exact contDiffOn_const.smulRight (actualOrdinaryReferenceMatrix_contDiffOn S q d)

theorem actualOrdinaryReferenceCoefficients_skew
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (v : Model 4) (X Y : AdjointModel) :
    inner ℝ (actualOrdinaryReferenceCoefficients S q z v X) Y +
      inner ℝ X (actualOrdinaryReferenceCoefficients S q z v Y) = 0 := by
  have hskew (d : Fin 4) : inner ℝ (actualOrdinaryReferenceMatrix S q d z X) Y +
      inner ℝ X (actualOrdinaryReferenceMatrix S q d z Y) = 0 := by
    rw [actualOrdinaryReferenceMatrix_eq_original S q d z hz]
    exact ordinaryReferenceOperator_skew S q z hz d X Y
  simp only [actualOrdinaryReferenceCoefficients,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    ← Finset.sum_add_distrib,← mul_add,hskew,mul_zero,Finset.sum_const_zero]

#print axioms actualOrdinaryReferenceMatrix_eq_original
#print axioms actualOrdinaryReferenceCoefficients_contDiffOn
#print axioms actualOrdinaryReferenceCoefficients_skew
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceCoefficients
end
