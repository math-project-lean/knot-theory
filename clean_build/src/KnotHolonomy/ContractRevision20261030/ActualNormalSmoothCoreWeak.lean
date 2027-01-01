import KnotHolonomy.ContractRevision20261030.ActualNormalSmoothCoreRows
import KnotHolonomy.ContractRevision20261030.FiniteLocalSmoothFormalTranspose

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original smooth physical one-form obeys the actual normal compact
test equation. Only the scalar test has compact off-axis support; the
original core tensor need not have compact support in this chart.
This equation retains the full original reference and Levi-Civita lower
matrix and is intended for the dense pair limit.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualNormalSmoothCoreWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open KnotHolonomy.ContractRevision20261029
open ActualNormalCoulombValueL2 ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits
open ActualNormalFourSourceL2 ActualFiniteWeakSourceIdentification ActualFiniteFormalAdjointIdentification
open KnotHolonomy.ContractRevision20261030
open ActualNormalScalarReadoutLinear ActualNormalSmoothCoreRows FiniteLocalSmoothFormalTranspose

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem actualNormalSmoothReference_compact_test
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpc : HasCompactSupport psi)
    (hps : tsupport psi ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (∫ z, ∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
      actualNormalFrozenScalarCoefficient S s z0 i.1 i.2 (nativeNormalTensorPullback S s T) z *
        finiteFormalTranspose
          (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
          (actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
          psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) =
    ∫ z, ASDDomains.coefficientBasis.repr
      (actualNormalTensorSourceRows S s z0
        (nativeNormalTensorPullback S s (nativeTensorTraceLast S.metricData.metric
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)))
        (nativeNormalTensorPullback S s (nativeTensorSelfDualOutput S.bundle S.metricData.metric
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)))
        r z) out * psi z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U : Set (Model 4) := OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  have hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    fun _ hz => hz.1
  let a := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2
  let b := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2
  let f := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    actualNormalFrozenScalarCoefficient S s z0 i.1 i.2 (nativeNormalTensorPullback S s T)
  have h := finiteFormalTranspose_localSmooth_test_identity U (S.atlas.charts s).offAxis_open
    a (fun i d =>
      (actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 d).mono hUc)
    b f (fun i =>
      (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn.mono hUc)
    (fun i => actualNormalFrozenScalarCoefficient_contDiffOn S s z0 i.1 i.2 _ U
      (nativeNormalTensorPullback_contDiffOn_offAxis S s T hT))
    (EuclideanSpace.basisFun (Fin 4) ℝ) psi hpsi hpc hps
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ U
  · rw [actualNormalSmoothReference_row_coefficient S hS s z0 hz0 T hT ⟨z,hz⟩ r out]
  · have hp0 : psi z = 0 := image_eq_zero_of_notMem_tsupport (fun hp => hz (hps hp))
    simp only [hp0,mul_zero]

#print axioms actualNormalSmoothReference_compact_test
end KnotHolonomy.ContractRevision20261030.ActualNormalSmoothCoreWeak
end
