import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowTestModels
import KnotHolonomy.ContractRevision20261029.ActualNormalRowTestReadback

/-! The ordinary compact row models read back as the SAME physical
metric-dual tests. The exact original fiber isometry and chart tangent
basis determine the physical tensor; projection uses the original Hodge. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowTestReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFixedChartTensorAssembly
open NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryIntrinsicPairing ActualOrdinaryPhysicalFourRows
open ActualOrdinaryDualRowTests ActualOrdinaryRowTestModels ActualNormalRowTestModels
open ActualNormalRowTestReadback ActualSelfDualMetricDualPairing ActualPhysicalAlternatingTestProjection
open ActualFrozenTwoTensorTrace

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualOrdinaryMetricDualFrozen_basis (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (i a : Fin 4) :
    actualOrdinaryMetricDualFrozen S q z0 i z (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      ∑ b : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 b i *
        chartMetric S.metricData.metric q z b a := by
  simp [actualOrdinaryMetricDualFrozen,Module.Basis.coord_apply,Finsupp.single_apply]

theorem actualOrdinaryMetricDualFrozen_physical (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (i a : Fin 4) :
    actualOrdinaryMetricDualFrozen S q z0 i z (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      S.metricData.metric.tensor ((extChartAt (𝓡 4) q).symm z)
        (ordinaryFrozenPhysicalFrame S q z0 z i) (chartFrame q z a) := by
  rw [actualOrdinaryMetricDualFrozen_basis]
  simp only [ordinaryFrozenPhysicalFrame,fixedMatrixFrame,map_sum,map_smul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,chartMetric]

def actualOrdinaryRowRawTwoTest (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (psi : AdjointModel) :
    TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z) :=
  Fin.cases 0 (fun k => actualMetricDualWedge S.completion S.metricData.metric
    ((extChartAt (𝓡 4) q).symm z)
    (ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairFirst (fourRowLowIndex k)))
    (ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairSecond (fourRowLowIndex k)))
    ((chartIsometry S.bundle S.adjoint q _ hz.2).symm psi)) r

theorem actualOrdinaryRowRawTwoTest_basis (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (index : Fin 2 → Fin 4) :
    chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
      (actualOrdinaryRowRawTwoTest S q z0 z hz r (psi z) (fun j => chartFrame q z (index j))) =
      actualOrdinaryRowRawTwoModel S q z0 r psi z
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) := by
  refine Fin.cases ?_ (fun k => ?_) r
  · change (chartIsometry S.bundle S.adjoint q _ hz.2) 0 = 0
    exact map_zero _
  · simp only [actualOrdinaryRowRawTwoTest,actualOrdinaryRowRawTwoModel,Fin.cases_succ,
      actualMetricDualWedge,ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
      ContinuousAlternatingMap.smulRight_apply,realCovectorWedge_apply,map_smul,
      LinearIsometryEquiv.apply_symm_apply,actualOrdinaryMetricDualFrozen_physical]

theorem actualOrdinaryRowRawTwoModel_readback (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (T : CovariantTensor S.bundle 2)
    (hT : nativeFixedChartModelTensor AdjointModel q T ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryRowRawTwoModel S q z0 r psi z) :
    T ((extChartAt (𝓡 4) q).symm z) =
      (actualOrdinaryRowRawTwoTest S q z0 z hz r (psi z)).toContinuousMultilinearMap := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 2 => actualFixedChartTangentBasis q z hz.1)
  intro index
  simp only [actualFixedChartTangentBasis_apply]
  apply (chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2).injective
  exact (ordinaryTensorCoefficient_isometry S q T index z hz).symm.trans
    ((congrArg (fun A => A (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) hT).trans
      (actualOrdinaryRowRawTwoTest_basis S q z0 z hz r psi index).symm)

theorem actualPhysicalSelfDualTest_ordinaryRow_readback
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (T : CovariantTensor S.bundle 2)
    (hT : nativeFixedChartModelTensor AdjointModel q T ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryRowRawTwoModel S q z0 r psi z) :
    actualPhysicalSelfDualTest S.bundle S.metricData.metric T ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryRowTwoTest S q z0 z hz r (psi z) := by
  rw [actualPhysicalSelfDualTest,actualPhysicalAlternatingTest,
    actualOrdinaryRowRawTwoModel_readback S q z0 z hz r psi T hT,
    actualTensorTwoAlternatingPart_of_alternating]
  refine Fin.cases ?_ (fun k => rfl) r
  simp only [actualOrdinaryRowRawTwoTest,actualOrdinaryRowTwoTest,Fin.cases_zero,nativeHodgeAt_zero,add_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.smul_apply]
  change (1/2 : ℝ) • (0 : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z)) = 0
  exact smul_zero _

theorem actualTensorZeroSection_ordinaryRow_readback
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (psi : Model 4 → AdjointModel) (T : CovariantTensor S.bundle 0)
    (hT : nativeFixedChartModelTensor AdjointModel q T ((extChartAt (𝓡 4) q).symm z) =
      actualNormalRowScalarModel r psi z) :
    actualTensorZeroSection S.bundle T ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryRowScalarTest S q z hz r (psi z) := by
  apply (chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2).injective
  have ht := congrArg (fun A => A Fin.elim0) hT
  have he : (fun j : Fin 0 => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.elim0 j)) =
      (Fin.elim0 : Fin 0 → Model 4) := Subsingleton.elim _ _
  have ht' : ordinaryTensorCoefficient S q T Fin.elim0 z =
      Fin.cases (-psi z) (fun _ => 0) r := by
    simpa only [ordinaryTensorCoefficient,he,actualNormalRowScalarModel,
      continuousMultilinearCurryFin0_symm_apply_apply] using ht
  rw [ordinaryTensorCoefficient_isometry S q T Fin.elim0 z hz] at ht'
  have he' : (fun j : Fin 0 => chartFrame q z (Fin.elim0 j)) =
      (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z)) := Subsingleton.elim _ _
  rw [he'] at ht'
  cases r using Fin.cases <;>
    simpa only [actualTensorZeroSection,actualOrdinaryRowScalarTest,Fin.cases_zero,Fin.cases_succ,
      map_neg,map_zero,LinearIsometryEquiv.apply_symm_apply] using ht'

#print axioms actualOrdinaryMetricDualFrozen_physical
#print axioms actualOrdinaryRowRawTwoModel_readback
#print axioms actualPhysicalSelfDualTest_ordinaryRow_readback
#print axioms actualTensorZeroSection_ordinaryRow_readback
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowTestReadback
end
