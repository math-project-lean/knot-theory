import KnotHolonomy.ContractRevision20261029.ActualNormalRowWeakIntegral
import KnotHolonomy.ContractRevision20261029.ActualNormalFrozenScalarUnits

set_option maxHeartbeats 8000000

set_option maxRecDepth 8192

/-! The actual intrinsic transpose is a pointwise linear functional of
the SAME rough one-tensor value. The original frozen coordinate units
give its exact finite scalar expansion. Only the fixed smooth tests are
differentiated; each resulting kernel is smooth on the full normal cover. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTransposeScalarKernel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverCovariantTensor NativeNormalCoverMetricGram
open ActualNormalIntrinsicReadout ActualNormalRowTestModels ActualNormalTransposeCompactSupport
open ActualNormalFrozenScalarUnits ActualNormalCoulombValueL2

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalTransposeLinear (s : Completion.Surface disk)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel →ₗ[ℝ] ℝ :=
  let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let ev (i : Fin 4) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel (fun _ => e i)).toLinearMap
  (-actualNormalFullDensity S s z) •
    ((∑ i : Fin 4, ∑ j : Fin 4, H i j •
      ((innerSLFlip ℝ (actualReferenceCoverCovariantTensor S hS s f z (fun _ => e j))).toLinearMap.comp (ev i))) +
    (2 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
      (H i j * H a c) •
        ((innerSLFlip ℝ (actualReferenceCoverCovariantTensor S hS s F z ![e a,e c,e j])).toLinearMap.comp (ev i)))

theorem actualNormalTransposeLinear_apply (s : Completion.Surface disk)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) :
    actualNormalTransposeLinear S hS s f F z (A z) =
      actualNormalWeightedTransposePairing S hS s A f F z := by
  simp only [actualNormalTransposeLinear,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,innerSLFlip_apply_apply,
    ContinuousMultilinearMap.apply_apply,smul_eq_mul,
    actualNormalWeightedTransposePairing,actualNormalIntrinsicTransposePairing]
  ring

def actualNormalTransposeScalarKernel (s : Completion.Surface disk) (z0 : Model 4)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  actualNormalWeightedTransposePairing S hS s
    (fun _ => actualNormalFrozenOneUnit S s z0 j input) f F z

theorem actualNormalWeightedTransposePairing_frozen_expansion
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) :
    actualNormalWeightedTransposePairing S hS s A f F z =
      ∑ j : Fin 4, ∑ input : Fin ASDDomains.coefficientDimension,
        actualNormalFrozenScalarCoefficient S s z0 j input A z *
          actualNormalTransposeScalarKernel S hS s z0 f F j input z := by
  rw [← actualNormalTransposeLinear_apply]
  conv_lhs => rw [actualNormalTensor_frozen_expansion S s z0 hz0 (A z)]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro input _
  exact congrArg (fun x => actualNormalFrozenScalarCoefficient S s z0 j input A z * x)
    (actualNormalTransposeLinear_apply S hS s f F (fun _ => actualNormalFrozenOneUnit S s z0 j input) z)

theorem actualNormalWeightedTransposePairing_contDiffOn
    (s : Completion.Surface disk)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hA : ContDiffOn ℝ ∞ A (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hf : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hF : ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) :
    ContDiffOn ℝ ∞ (actualNormalWeightedTransposePairing S hS s A f F)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  have hH (i j : Fin 4) : ContDiffOn ℝ ∞
      (fun z => (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹ i j)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    (actualCoverInverseMetric_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) i j).contDiffOn
  have hDf := actualReferenceCoverCovariantTensor_contDiffOn S hS s f hf
  have hDF := actualReferenceCoverCovariantTensor_contDiffOn S hS s F hF
  have heval {p : ℕ}
      (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
      (hT : ContDiffOn ℝ ∞ T (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
      (v : Fin p → Model 4) : ContDiffOn ℝ ∞ (fun z => T z v)
        (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model 4) AdjointModel v).contDiff.comp_contDiffOn hT
  apply (actualNormalFullDensity_contDiff S hS s).contDiffOn.mul
  apply ContDiffOn.neg
  apply ContDiffOn.add
  · apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact (hH i j).mul ((heval A hA _).inner ℝ (heval _ hDf _))
  · apply contDiffOn_const.mul
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro c _
    exact ((hH i j).mul (hH a c)).mul ((heval A hA _).inner ℝ (heval _ hDF _))

theorem actualNormalTransposeScalarKernel_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) :
    ContDiffOn ℝ ∞ (actualNormalTransposeScalarKernel S hS s z0 f F j input)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  exact actualNormalWeightedTransposePairing_contDiffOn S hS s _ f F contDiffOn_const hf.contDiffOn hF.contDiffOn

#print axioms actualNormalWeightedTransposePairing_frozen_expansion
#print axioms actualNormalTransposeScalarKernel_contDiffOn
end KnotHolonomy.ContractRevision20261029.ActualNormalTransposeScalarKernel
end
