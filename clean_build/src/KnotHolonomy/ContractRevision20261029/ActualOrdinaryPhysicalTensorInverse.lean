import KnotHolonomy.ContractRevision20261029.ActualOrdinaryMetricPrimal
import KnotHolonomy.ContractRevision20261029.ActualSelfDualContractionInjectivity

/-! Pointwise reconstruction in the literal original ordinary chart,
and its invertible frozen physical basis. No orthogonality at a moving
point is asserted. Three selfdual rows determine the original form. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTensorInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFixedChartTensorAssembly NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryPhysicalFourRows ActualFrozenTwoTensorTrace
open ActualSelfDualContractionInjectivity

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryPointTensor {p : ℕ} (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z))
      (Fiber S.bundle ((extChartAt (𝓡 4) q).symm z)) :=
  nativeFixedChartTensorAssembly AdjointModel (V := Fiber S.bundle) q (fun _ => D)
    ((extChartAt (𝓡 4) q).symm z)

theorem actualOrdinaryPointTensor_coefficient {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) (index : Fin p → Fin 4) :
    ordinaryTensorCoefficient S q
      (nativeFixedChartTensorAssembly AdjointModel (V := Fiber S.bundle) q (fun _ => D)) index z =
      D (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) := by
  change nativeFixedChartModelTensor AdjointModel q
    (nativeFixedChartTensorAssembly AdjointModel (V := Fiber S.bundle) q (fun _ => D))
      ((extChartAt (𝓡 4) q).symm z) _ = _
  rw [nativeFixedChartTensorAssembly_model AdjointModel q (fun _ => D) _
    (nativeTensorChartBase_inverse_mem AdjointModel q z hz)]

def actualOrdinaryFrozenPhysicalBasis
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z)) :=
  (actualFixedChartTangentBasis q z hz).map
    (Matrix.toLinearEquiv (actualFixedChartTangentBasis q z hz)
      (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (nativeChartMetricSqrt_posDef S.completion S.metricData.metric q z0 hz0).inv.isUnit))

theorem actualOrdinaryFrozenPhysicalBasis_apply
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target) (i : Fin 4) :
    actualOrdinaryFrozenPhysicalBasis S q z0 hz0 z hz i = ordinaryFrozenPhysicalFrame S q z0 z i := by
  change (Matrix.toLin (actualFixedChartTangentBasis q z hz) (actualFixedChartTangentBasis q z hz)
    (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0))
      (actualFixedChartTangentBasis q z hz i) = _
  rw [Matrix.toLin_self]
  simp only [actualFixedChartTangentBasis_apply,ordinaryFrozenPhysicalFrame,fixedMatrixFrame]

theorem actualOrdinarySelfDual_eq_of_three_rows
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ] W)
    (hA : ASDGeometry.hodgeAt S.completion S.metricData.metric _ A = A)
    (hB : ASDGeometry.hodgeAt S.completion S.metricData.metric _ B = B)
    (h : ∀ r : Fin 3,
      A ![ordinaryFrozenPhysicalFrame S q z0 z 0,ordinaryFrozenPhysicalFrame S q z0 z r.succ] =
        B ![ordinaryFrozenPhysicalFrame S q z0 z 0,ordinaryFrozenPhysicalFrame S q z0 z r.succ]) : A=B := by
  let b := actualOrdinaryFrozenPhysicalBasis S q z0 hz0 z hz
  have hrow (i : Fin 4) : A ![b 0,b i] = B ![b 0,b i] := by
    refine Fin.cases ?_ (fun r => ?_) i
    · rw [actualTwoForm_same,actualTwoForm_same]
    · simpa only [b,actualOrdinaryFrozenPhysicalBasis_apply] using h r
  apply actualSelfDual_eq_of_contraction S.completion S.metricData.metric _ A B hA hB (b 0) (b.ne_zero 0)
  intro w
  rw [← b.sum_repr w]
  change A.toContinuousMultilinearMap.toMultilinearMap ![b 0,∑ i, b.repr w i • b i] =
    B.toContinuousMultilinearMap.toMultilinearMap ![b 0,∑ i, b.repr w i • b i]
  rw [← NativeTwoSlotAlgebra.twoSlotLinear_apply,← NativeTwoSlotAlgebra.twoSlotLinear_apply]
  simp only [map_sum,map_smul,NativeTwoSlotAlgebra.twoSlotLinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t : W => b.repr w i • t) (hrow i)

#print axioms actualOrdinaryPointTensor_coefficient
#print axioms actualOrdinaryFrozenPhysicalBasis_apply
#print axioms actualOrdinarySelfDual_eq_of_three_rows
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTensorInverse
end
