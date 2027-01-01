import KnotHolonomy.ContractRevision20261030.ActualNormalScalarReadoutLinear
import KnotHolonomy.ContractRevision20261030.ActualNormalTensorOutputRows
import KnotHolonomy.ContractRevision20261029.ActualFiniteWeakSourceIdentification

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The same smooth physical one-form satisfies the literal scalarized
normal first-order system. The source is the trace and self-dual
exterior output of its original reference covariant derivative.
All original lower coefficients are retained. This is pointwise on the
off-axis normal chart and makes no assumption about a rough limit.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualNormalSmoothCoreRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeFirstJetCurvature
open NativeTensorTraceLast NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
  (actualFirstJetTensor_eq_nativeCovariantTensor)
open KnotHolonomy.ContractRevision20261029
open ActualNormalOneFormJetExpansion ActualNormalCoulombValueL2 ActualNormalCoulombCoefficients
open ActualNormalLowerCoefficientOperators ActualNormalFrozenScalarUnits
open ActualNormalScalarUnitComparison ActualNormalFourSourceL2 ActualFiniteWeakSourceIdentification
open KnotHolonomy.ContractRevision20261030
open ActualNormalScalarReadoutLinear ActualNormalTensorOutputRows

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualNormalModelCoulombRow_scalar
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) (hT : DifferentiableAt ℝ T z)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ASDDomains.coefficientBasis.repr (actualNormalModelCoulombRow S hS s z0 r T z) out =
      finiteWeakFirstOrderValue
        (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
          actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
        (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
        (fun i => actualNormalFrozenScalarCoefficient S s z0 i.1 i.2 T)
        (fun i d z => fderiv ℝ (actualNormalFrozenScalarCoefficient S s z0 i.1 i.2 T) z
          (EuclideanSpace.basisFun (Fin 4) ℝ d)) z := by
  classical
  have hc : finiteWeakFirstOrderValue
      (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
        actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
      (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
      (fun i => actualNormalFrozenScalarCoefficient S s z0 i.1 i.2 T)
      (fun i d y => fderiv ℝ (actualNormalFrozenScalarCoefficient S s z0 i.1 i.2 T) y
        (EuclideanSpace.basisFun (Fin 4) ℝ d)) z =
      (∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z0 r j d z *
        fderiv ℝ (actualNormalFrozenScalarCoefficient S s z0 j out T) z
          (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
      ASDDomains.coefficientBasis.repr
        (actualNormalOneFormLowerOperator S hS s z0 r z (T z)) out := by
    have hl : (∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
        actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2 z *
          actualNormalFrozenScalarCoefficient S s z0 i.1 i.2 T z) =
        ASDDomains.coefficientBasis.repr
          (actualNormalOneFormLowerOperator S hS s z0 r z (T z)) out := by
      simpa only [Fintype.sum_prod_type] using
        (actualNormalLowerScalarMatrix_expansion S hS s z0 hz0 r out T z).symm
    unfold finiteWeakFirstOrderValue
    rw [hl]
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single out]
    · simp only [actualNormalScalarPrincipalCoefficient,if_true]
    · intro input _ hi
      simp only [actualNormalScalarPrincipalCoefficient,if_neg hi,zero_mul,Finset.sum_const_zero]
    · simp
  rw [hc]
  simp only [actualNormalModelCoulombRow,map_add,map_sum,map_smul,
    Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  rw [actualNormalFrozenScalarCoefficient_fderiv S s z0 j out T z
    (EuclideanSpace.basisFun (Fin 4) ℝ d) hT]

theorem actualNormalSmoothReference_row_coefficient
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ASDDomains.coefficientBasis.repr
      (actualNormalTensorSourceRows S s z0
        (nativeNormalTensorPullback S s (nativeTensorTraceLast S.metricData.metric
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)))
        (nativeNormalTensorPullback S s (nativeTensorSelfDualOutput S.bundle S.metricData.metric
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)))
        r z.val) out =
      finiteWeakFirstOrderValue
        (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
          actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
        (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
        (fun i => actualNormalFrozenScalarCoefficient S s z0 i.1 i.2
          (nativeNormalTensorPullback S s T))
        (fun i d y => fderiv ℝ (actualNormalFrozenScalarCoefficient S s z0 i.1 i.2
          (nativeNormalTensorPullback S s T)) y (EuclideanSpace.basisFun (Fin 4) ℝ d)) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hp := actualSmoothFirstJet_coulomb_principal_lower S hS s z0 T hT z r
  rw [actualFirstJetTensor_eq_nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis T hT,
    ← actualNormalOneFormLowerOperator_apply S hS s z0 z.val r
      (nativeNormalTensorPullback S s T)] at hp
  rw [actualNormalTensorOutput_fourRows S hS s z0 hz0 _ z r,hp]
  change ASDDomains.coefficientBasis.repr
    (actualNormalModelCoulombRow S hS s z0 r (nativeNormalTensorPullback S s T) z.val) out = _
  exact actualNormalModelCoulombRow_scalar S hS s z0 hz0 _ z.val
    (((nativeNormalTensorPullback_contDiffOn_offAxis S s T hT).contDiffAt
      ((S.atlas.charts s).offAxis_open.mem_nhds z.property)).differentiableAt (by simp)) r out

#print axioms actualNormalModelCoulombRow_scalar
#print axioms actualNormalSmoothReference_row_coefficient
end KnotHolonomy.ContractRevision20261030.ActualNormalSmoothCoreRows
end
