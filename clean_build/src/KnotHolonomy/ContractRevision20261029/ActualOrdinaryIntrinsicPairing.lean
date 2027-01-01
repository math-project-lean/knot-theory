import KnotHolonomy.ContractRevision20261029.ActualOrdinaryNativeCovariant
import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicReadout

/-! Exact original physical pairings in an ordinary chart. Both tensors
use the original adjoint isometry and the SAME actual chart basis.
No smoothness of a tensor or of the preferred orthonormal frame is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryIntrinsicPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeMetricCoordinates
open NativeAdjointChartIsometry NativeEndParameterGeometry NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryRankTwoGreen
open ActualNormalIntrinsicPairing ActualNormalIntrinsicReadout ActualNormalIntrinsicDivergencePairing
open ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem ordinaryTensorCoefficient_isometry {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p)
    (index : Fin p → Fin 4) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ordinaryTensorCoefficient S q T index z =
      chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
        (T ((extChartAt (𝓡 4) q).symm z) (fun j => chartFrame q z (index j))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [chartIsometry_apply,Trivialization.coe_continuousLinearEquivAt_eq]
  change (trivializationAt AdjointModel (Fiber S.bundle) q).continuousLinearMapAt ℝ
    ((extChartAt (𝓡 4) q).symm z) (T ((extChartAt (𝓡 4) q).symm z)
      (fun j => (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ
        ((extChartAt (𝓡 4) q).symm z) (EuclideanSpace.basisFun (Fin 4) ℝ (index j)))) = _
  congr 2
  funext j
  exact (chartFrame_eq_native_symmL q z hz.1 (index j)).symm

theorem actualEndFrame_tensor_pairing_ordinary {p : ℕ}
    (hS : S.GeometryConditions) (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (T U : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let x := (extChartAt (𝓡 4) q).symm z
    (∑ index : Fin p → Fin 4,
      inner ℝ (T x (fun j => actualParallelEndFrame S.completion nu circle0 side anchor (index j) x))
        (U x (fun j => actualParallelEndFrame S.completion nu circle0 side anchor (index j) x))) =
      ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4,
        (∏ j : Fin p, ordinaryInverseMetric S.metricData.metric q z (i j) (k j)) *
          inner ℝ (ordinaryTensorCoefficient S q T i z) (ordinaryTensorCoefficient S q U k z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  dsimp only
  rw [actualEndFrame_tensor_pairing_in_basis S hS circle0 side anchor _ hztail
    (actualFixedChartTangentBasis q z hz.1)]
  simp only [actualFixedChartTangentBasis_gram,actualFixedChartTangentBasis_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [ordinaryTensorCoefficient_isometry S q T i z hz,
    ordinaryTensorCoefficient_isometry S q U k z hz,LinearIsometryEquiv.inner_map_map]

theorem actualEndFrame_oneform_pairing_ordinary
    (hS : S.GeometryConditions) (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (T U : CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let x := (extChartAt (𝓡 4) q).symm z
    let e := fun i => actualParallelEndFrame S.completion nu circle0 side anchor i x
    (∑ i : Fin 4, inner ℝ (T x (fun _ => e i)) (U x (fun _ => e i))) =
      ∑ i : Fin 4, ∑ j : Fin 4, ordinaryInverseMetric S.metricData.metric q z i j *
        inner ℝ (ordinaryTensorCoefficient S q T (fun _ => i) z)
          (ordinaryTensorCoefficient S q U (fun _ => j) z) := by
  simpa only [actualSum_finOne,Fin.prod_univ_one] using
    actualEndFrame_tensor_pairing_ordinary S hS circle0 side anchor q z hz hztail T U

#print axioms ordinaryTensorCoefficient_isometry
#print axioms actualEndFrame_tensor_pairing_ordinary
#print axioms actualEndFrame_oneform_pairing_ordinary
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryIntrinsicPairing
end

