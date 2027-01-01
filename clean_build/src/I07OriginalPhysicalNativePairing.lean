import I07OriginalPhysicalAdjoint
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryMetricPrimal

/-! Actual native scalar/self-dual output, with the genuine half-ordered
pairing, equals the primal integrand whose formal adjoint was verified in
I07OriginalPhysicalAdjoint.  The SAME original native connection is supplied. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace I07OriginalPhysicalNativePairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFixedChartTensorAssembly
open NativeAdjointChartIsometry NativeTensorTraceLast NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryIntrinsicPairing ActualOrdinaryPhysicalFourRows
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration ActualOrdinaryScalarGreen
open ActualOrdinaryReferenceCoefficients ActualOrdinaryNativeCovariant
open ActualScalarTestCovariantReadout ActualOrdinaryMetricPrimal
open I07OriginalPhysicalAdjoint

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The native original differential expression directly supplies the genuine
primal pairing.  The two-form F itself, without doubling, is the input test. -/
theorem genuinePrimal_actualNative
    (q : ASDGeometry.Complement S.completion)
    (u : CovariantTensor S.bundle 1)
    (hu : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel u)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (z : Model 4)
    (hz : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      ASDGeometry.hodgeAt S.completion S.metricData.metric ((extChartAt (𝓡 4) q).symm z)
        (F ((extChartAt (𝓡 4) q).symm z)) = F ((extChartAt (𝓡 4) q).symm z)) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    let x := (extChartAt (𝓡 4) q).symm z
    let D := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val u hu
    ordinaryVolumeDensity S.metricData.metric q z *
      (inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (nativeTensorTraceLast S.metricData.metric D) x)
        (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (actualSectionZeroTensor S.bundle f) x) +
      (1/2:ℝ) * inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric D) x)
        (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (fun y => (F y).toContinuousMultilinearMap) x)) =
      genuinePrimalPairing S q
        (fun b => ordinaryTensorCoefficient S q u (fun _ => b))
        (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0)
        (fun c d => ordinaryTensorCoefficient S q (fun y => (F y).toContinuousMultilinearMap) ![c,d]) z := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  let x := (extChartAt (𝓡 4) q).symm z
  let D := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val u hu
  let I := chartIsometry S.bundle S.adjoint q x hz.2
  have hs : inner ℝ (∑ i : Fin 4, D x ![metricFrame S.metricData.metric x i,
      metricFrame S.metricData.metric x i]) (f x) =
      ∑ a : Fin 4, ∑ b : Fin 4, ordinaryInverseMetric S.metricData.metric q z a b *
        inner ℝ (ordinaryTensorCoefficient S q D ![a,b] z)
          (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z) := by
    rw [←I.inner_map_map,actualPhysicalTrace_ordinary S q z hz D,
      ordinaryTensorCoefficient_isometry S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z hz]
    simp only [actualSectionZeroTensor_apply,sum_inner,real_inner_smul_left]
    rfl
  have ht := actualMetricTwo_pairing_ordinary S q z hz D (fun y => (F y).toContinuousMultilinearMap)
  dsimp only at ht
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap] at ht
  dsimp only
  rw [genuineTargetPairing_eq_metric S D (actualSectionZeroTensor S.bundle f) F x hF]
  change ordinaryVolumeDensity S.metricData.metric q z *
    (inner ℝ (∑ i : Fin 4, D x ![metricFrame S.metricData.metric x i,metricFrame S.metricData.metric x i])
      (f x) + ∑ i : Fin 4, ∑ j : Fin 4, inner ℝ
        (D x ![metricFrame S.metricData.metric x i,metricFrame S.metricData.metric x j])
        (F x ![metricFrame S.metricData.metric x i,metricFrame S.metricData.metric x j])) = _
  rw [hs,ht]
  simp_rw [show D = nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val u hu from rfl,
    actualOrdinaryNativeOne_coefficient S q u hu _ _ z hz]
  dsimp only [genuinePrimalPairing,ordinaryScalarFirstPairing,ordinaryRankTwoFirstPairing]
  ring

end I07OriginalPhysicalNativePairing
end
