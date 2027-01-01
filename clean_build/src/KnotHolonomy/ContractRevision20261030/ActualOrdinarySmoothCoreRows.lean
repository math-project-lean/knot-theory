import KnotHolonomy.ContractRevision20261029.ActualOrdinaryNativeCovariant
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakTensorRows

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Exact ordinary-coordinate rows of the original reference derivative of
the SAME smooth one-form. Its classical scalar partials are inserted in
the already verified weak-tensor assembly; the resulting tensor is the
actual native covariant derivative on every chart point.

This is a local algebraic supplier for the original m-core weak-flux
identity, not a new regularity premise for a rough pair limit. Every
original core supplies the displayed smoothness. The original weight
term and the completed-pair limit still have to be connected separately.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinarySmoothCoreRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryConnectionOperator ActualOrdinaryNativeCovariant
open ActualOrdinaryReferenceCoefficients ActualOrdinaryRankTwoGreen ActualOrdinaryLowerRows
open ActualOrdinaryMaximalL2 ActualOrdinaryWeakCovariantTensor ActualOrdinaryFrozenWeakPartials
open ActualOrdinaryFourRowReadout ActualOrdinaryRowFormalIdentification
open ActualOrdinaryWeakTensorRows ActualFiniteWeakSourceIdentification

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinarySmoothScalarPartial
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle 1)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
    (z : Model 4) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact fderiv ℝ (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
    T q (fun _ => j) out) z (EuclideanSpace.basisFun (Fin 4) ℝ d)

theorem actualOrdinarySmoothScalarPartial_vector
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel T)
    (j d : Fin 4) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    (∑ out : Fin ASDDomains.coefficientDimension,
      actualOrdinarySmoothScalarPartial S q T j out d z • ASDDomains.coefficientBasis out) =
      fderiv ℝ (ordinaryTensorCoefficient S q T (fun _ => j)) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  calc
    _ = ∑ out : Fin ASDDomains.coefficientDimension,
        ASDDomains.coefficientBasis.repr
          (fderiv ℝ (ordinaryTensorCoefficient S q T (fun _ => j)) z
            (EuclideanSpace.basisFun (Fin 4) ℝ d)) out • ASDDomains.coefficientBasis out := by
      apply Finset.sum_congr rfl
      intro out _
      rw [actualOrdinarySmoothScalarPartial,
        ordinaryTensorCoefficient_repr_fderiv S q T (fun _ => j) out z
          (EuclideanSpace.basisFun (Fin 4) ℝ d) hT hz]
    _ = _ := ASDDomains.coefficientBasis.sum_repr _

theorem actualOrdinarySmoothFirstTensor_basis
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel T)
    (a b : Fin 4) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualOrdinaryWeakFirstTensor S q T (actualOrdinarySmoothScalarPartial S q T) z
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] =
    ordinaryTensorCoefficient S q
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      ![a,b] z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualOrdinaryWeakFirstTensor_basis,
    actualOrdinarySmoothScalarPartial_vector S q T hT b a z hz,
    actualOrdinaryNativeOne_coefficient S q T hT a b z hz]
  simp only [ordinaryOneDerivative,actualOrdinaryRemainderLinear_apply]
  abel

theorem actualOrdinarySmoothReference_row_coefficient
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel T)
    (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ASDDomains.coefficientBasis.repr
      (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => ordinaryTensorCoefficient S q
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
          ![a,b] z) r) out =
      finiteWeakFirstOrderValue
        (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
          actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
        (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
        (fun i => actualOrdinaryFrozenScalarValue S q z0 T i.1 i.2)
        (fun i => actualOrdinaryFrozenPartial S q z0
          (actualOrdinarySmoothScalarPartial S q T) i.1 i.2) z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have he : (fun a b => ordinaryTensorCoefficient S q
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      ![a,b] z) =
      (fun a b => actualOrdinaryWeakFirstTensor S q T (actualOrdinarySmoothScalarPartial S q T) z
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) := by
    funext a b
    exact (actualOrdinarySmoothFirstTensor_basis S q T hT a b z hz).symm
  rw [he]
  exact actualOrdinaryWeakFirstTensor_row_coefficient S q z0 hz0 T
    (actualOrdinarySmoothScalarPartial S q T) z hz r out

#print axioms actualOrdinarySmoothScalarPartial_vector
#print axioms actualOrdinarySmoothFirstTensor_basis
#print axioms actualOrdinarySmoothReference_row_coefficient
end KnotHolonomy.ContractRevision20261030.ActualOrdinarySmoothCoreRows
end
