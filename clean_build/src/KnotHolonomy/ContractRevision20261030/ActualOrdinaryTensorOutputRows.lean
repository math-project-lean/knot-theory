import KnotHolonomy.ContractRevision20261029.ActualOrdinaryFourRowsFullSource
import KnotHolonomy.ContractRevision20261030.ActualReferenceFirstTensorSplit

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The exact scalar trace and genuine self-dual exterior output of any
physical rank-two tensor have the original ordinary four-row readout.
The scalar row has its original minus sign and the self-dual rows their
original factor two. No differentiability of the tensor is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryTensorOutputRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeMetricTraceBasis
open NativeTensorTraceLast NativeWeakCurvatureConstruction NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryPhysicalFourRows
open ActualOrdinaryRowSourcePairing ActualOrdinaryFourRowReadout ActualOrdinaryMaximalL2
open ActualOrdinaryDualRowTests
open ActualFrozenTwoTensorTrace

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualOrdinaryTensorOutput_fourRows
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 2) :
    actualOrdinarySourceFourRows S q z0 z hz
      (nativeTensorTraceLast S.metricData.metric T ((extChartAt (𝓡 4) q).symm z) Fin.elim0)
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (nativeTensorExteriorOutput S.bundle T) ((extChartAt (𝓡 4) q).symm z)) =
      ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => ordinaryTensorCoefficient S q T ![a,b] z) := by
  have ht : nativeTensorTraceLast S.metricData.metric T ((extChartAt (𝓡 4) q).symm z)
      Fin.elim0 = ∑ i : Fin 4, T ((extChartAt (𝓡 4) q).symm z)
        ![metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) i,
          metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) i] := by
    rw [nativeTensorTraceLast_zero]
    simp only [actualMetricTraceTensor,ContinuousMultilinearMap.constOfIsEmpty_apply,
      actualTwoTensor_trace_eq_metricFrame]
  rw [ht]
  funext r
  refine Fin.cases ?_ (fun k => ?_) r
  · simpa only [actualOrdinarySourceFourRows,ordinaryFourJetReadout,Fin.cases_zero]
      using congrArg Neg.neg (actualPhysicalTrace_ordinary S q z hz T)
  · have he := actualPhysicalSelfDual_ordinary_frozen S q z0 z hz
      (nativeTensorExteriorOutput S.bundle T) (fourRowLowIndex k)
    have hAlt : ordinaryPhysicalFormCoefficients S q z hz
        (nativeTensorExteriorOutput S.bundle T) =
        alternatingJetCoefficients (fun a b => ordinaryTensorCoefficient S q T ![a,b] z) := by
      change ordinaryPhysicalFormCoefficients S q z hz
        (fun x => antisymmetricDerivative (S.bundle.Fiber x) (T x)) = _
      exact actualPhysicalAlternatingCoefficients_ordinary S q z hz T
    rw [hAlt] at he
    have hk : fourRowLowIndex k = Fin.castLE (by decide : 3 ≤ 6) k := by
      fin_cases k <;> rfl
    simpa only [actualOrdinarySourceFourRows,ordinaryFourJetReadout,Fin.cases_succ,hk,
      ContinuousAlternatingMap.smul_apply,nativeTensorExteriorOutput] using he

theorem actualOrdinaryTensorOutput_scalarRows
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 2) (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    actualOrdinaryScalarSourceRows S q z0 (nativeTensorTraceLast S.metricData.metric T)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) r out z =
      ASDDomains.coefficientBasis.repr
        (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
          (fun a b => ordinaryTensorCoefficient S q T ![a,b] z) r) out := by
  have h := actualOrdinarySourceFourRows_repr S q z0 z hz
    (nativeTensorTraceLast S.metricData.metric T)
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric T)
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
      (nativeTensorExteriorOutput S.bundle T) ((extChartAt (𝓡 4) q).symm z)) rfl r out
  rw [actualOrdinaryTensorOutput_fourRows S q z0 z hz T] at h
  exact h.symm

#print axioms actualOrdinaryTensorOutput_fourRows
#print axioms actualOrdinaryTensorOutput_scalarRows
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryTensorOutputRows
end
