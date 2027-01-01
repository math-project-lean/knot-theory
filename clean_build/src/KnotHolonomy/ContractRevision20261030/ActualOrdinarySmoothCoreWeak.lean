import KnotHolonomy.ContractRevision20261030.ActualOrdinarySmoothCoreRows
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryTensorOutputRows
import KnotHolonomy.ContractRevision20261030.FiniteLocalSmoothFormalTranspose

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original smooth one-form, without a compact support hypothesis,
satisfies the exact ordinary compact-test equation for its reference
derivative. Its coefficients, lower terms, negative trace, and twice
self-dual source are all the original physical ones. This is the dense
core identity needed before taking the closed-pair limit.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinarySmoothCoreWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryMaximalL2 ActualOrdinaryFrozenWeakPartials
open ActualOrdinaryLowerRows ActualOrdinaryRowFormalIdentification
open ActualFiniteFormalAdjointIdentification ActualFiniteWeakSourceIdentification
open KnotHolonomy.ContractRevision20261030
open ActualOrdinarySmoothCoreRows ActualOrdinaryTensorOutputRows FiniteLocalSmoothFormalTranspose

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualOrdinarySmoothFrozenScalar_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ContDiffOn ℝ ∞ (actualOrdinaryFrozenScalarValue S q z0 T j out)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  unfold actualOrdinaryFrozenScalarValue
  apply ContDiffOn.sum
  intro i _
  exact contDiffOn_const.mul
    (nativeSmoothTensorCoefficient_contDiffOn AdjointModel ASDDomains.coefficientBasis
      T hT q (fun _ => i) out)

theorem actualOrdinarySmoothFrozenScalar_fderiv
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    fderiv ℝ (actualOrdinaryFrozenScalarValue S q z0 T j out) z
      (EuclideanSpace.basisFun (Fin 4) ℝ d) =
      actualOrdinaryFrozenPartial S q z0 (actualOrdinarySmoothScalarPartial S q T) j out d z := by
  have hU := (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).mem_nhds hz
  have hd (i : Fin 4) : DifferentiableAt ℝ
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => i) out) z :=
    ((nativeSmoothTensorCoefficient_contDiffOn AdjointModel ASDDomains.coefficientBasis
      T hT q (fun _ => i) out).contDiffAt hU).differentiableAt (by simp)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hd i).hasFDerivAt.const_mul
      (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j))
  have he := congrArg (fun L : Model 4 →L[ℝ] ℝ =>
    L (EuclideanSpace.basisFun (Fin 4) ℝ d)) hsum.fderiv
  change fderiv ℝ (fun y => ∑ i : Fin 4,
    nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j *
      tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => i) out y) z
    (EuclideanSpace.basisFun (Fin 4) ℝ d) = _
  simpa only [actualOrdinaryFrozenScalarValue,actualOrdinaryFrozenPartial,
    actualOrdinarySmoothScalarPartial,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul] using he

theorem actualOrdinarySmoothReference_compact_test
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpc : HasCompactSupport psi)
    (hps : tsupport psi ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    (∫ z, ∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
      actualOrdinaryFrozenScalarValue S q z0 T i.1 i.2 z *
        finiteFormalTranspose
          (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
          (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
          psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) =
    ∫ z, actualOrdinaryScalarSourceRows S q z0
      (nativeTensorTraceLast S.metricData.metric
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
      r out z * psi z := by
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let a := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2
  let b := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2
  let f := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    actualOrdinaryFrozenScalarValue S q z0 T i.1 i.2
  have h := finiteFormalTranspose_localSmooth_test_identity U
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q)
    a (fun i d => actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d)
    b f (fun i => (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn)
    (fun i => actualOrdinarySmoothFrozenScalar_contDiffOn S q z0 T hT i.1 i.2)
    (EuclideanSpace.basisFun (Fin 4) ℝ) psi hpsi hpc hps
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ U
  · have hder (i : Fin 4 × Fin ASDDomains.coefficientDimension) (d : Fin 4) :
        fderiv ℝ (f i) z (EuclideanSpace.basisFun (Fin 4) ℝ d) =
        actualOrdinaryFrozenPartial S q z0 (actualOrdinarySmoothScalarPartial S q T) i.1 i.2 d z :=
      actualOrdinarySmoothFrozenScalar_fderiv S q z0 T hT i.1 i.2 d z hz
    rw [actualOrdinaryTensorOutput_scalarRows S q z0 z hz _ r out,
      actualOrdinarySmoothReference_row_coefficient S q z0 hz0 T hT z hz r out]
    unfold finiteWeakFirstOrderValue
    simp only [hder,a,b,f]
  · have hp0 : psi z = 0 := image_eq_zero_of_notMem_tsupport (fun hp => hz (hps hp))
    simp only [hp0,mul_zero]

#print axioms actualOrdinarySmoothFrozenScalar_contDiffOn
#print axioms actualOrdinarySmoothFrozenScalar_fderiv
#print axioms actualOrdinarySmoothReference_compact_test
end KnotHolonomy.ContractRevision20261030.ActualOrdinarySmoothCoreWeak
end
