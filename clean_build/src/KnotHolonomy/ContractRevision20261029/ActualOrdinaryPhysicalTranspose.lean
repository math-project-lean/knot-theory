import KnotHolonomy.ContractRevision20261029.ActualOrdinaryIntrinsicReadout
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceGreen
import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicGreen

/-! The actual intrinsic maximal transpose, in the ordinary chart with
the original positive metric density. Only the original smooth scalar
and two-form tests are differentiated; the maximal field is unchanged. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTranspose
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration
open ActualOrdinaryScalarGreen ActualOrdinaryReferenceCoefficients ActualOrdinaryReferenceGreen
open ActualOrdinaryNativeCovariant ActualOrdinaryIntrinsicPairing ActualOrdinaryIntrinsicReadout
open ActualNormalIntrinsicGreen ActualScalarTestCovariantReadout
open ActualPhysicalIntrinsicWeakIdentity ActualNormalIntrinsicReadout ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem ordinaryInverseMetric_symm (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (i j : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ordinaryInverseMetric S.metricData.metric q z j i = ordinaryInverseMetric S.metricData.metric q z i j := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have h : (chartMetric S.metricData.metric q z).IsSymm := by
    ext a b
    exact chartMetric_symmetric S.metricData.metric q z b a
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) h.inv

include hS in
theorem actualIntrinsicTransposePairing_ordinary
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
    let f0 := actualSectionZeroTensor S.bundle f
    ordinaryVolumeDensity S.metricData.metric q z *
      actualIntrinsicTransposePairing S circle0 side anchor u chi f F hF
        ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryWeightedTranspose S q
        (fun j => ordinaryTensorCoefficient S q T (fun _ => j))
        (ordinaryTensorCoefficient S q f0 Fin.elim0)
        (fun j k => ordinaryTensorCoefficient S q (fun x => (F x).toContinuousMultilinearMap) ![j,k]) z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  let f0 := actualSectionZeroTensor S.bundle f
  let F2 : CovariantTensor S.bundle 2 := fun x => (F x).toContinuousMultilinearMap
  let Hm := ordinaryInverseMetric S.metricData.metric q z
  let B := actualOrdinaryReferenceCoefficients S q
  let A := fun j => ordinaryTensorCoefficient S q T (fun _ => j)
  let ff := ordinaryTensorCoefficient S q f0 Fin.elim0
  let FF := fun j k => ordinaryTensorCoefficient S q F2 ![j,k]
  have hf0 := actualSectionZeroTensor_smooth S.bundle S.adjoint f hf
  have h1 := actualEndFrame_oneform_pairing_ordinary S hS circle0 side anchor q z hz hztail T
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val f0 hf0)
  have h3 := actualEndFrame_firstTwoTrace_pairing_ordinary S hS circle0 side anchor q z hz hztail T
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val F2 hF)
  dsimp only at h1 h3
  have hfread (i : Fin 4) := actualScalarTest_covariant_endFrame S hS circle0 side anchor f hf
    ((extChartAt (𝓡 4) q).symm z) hztail i
  simp only [f0] at h1
  simp_rw [hfread] at h1
  simp_rw [actualOrdinaryNativeZero_coefficient S q (actualSectionZeroTensor S.bundle f) hf0 _ z hz] at h1
  simp_rw [actualOrdinaryNativeTwo_coefficient S q F2 hF _ _ _ z hz] at h3
  have h0 : (∑ i : Fin 4, ∑ j : Fin 4, Hm i j * inner ℝ (A i z)
      (ordinaryScalarDerivative B ff j z)) =
      ∑ a : Fin 4, ∑ b : Fin 4, Hm a b * inner ℝ (A b z)
        (ordinaryScalarDerivative B ff a z) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show Hm b a = Hm a b from ordinaryInverseMetric_symm S q z a b]
  have htwo : (∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
      (Hm i j*Hm a c)*inner ℝ (A i z) (ordinaryTwoDerivative S.metricData.metric q B FF a c j z)) =
      ∑ a : Fin 4, ∑ c : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      (Hm a c*Hm i j)*inner ℝ (A i z) (ordinaryTwoDerivative S.metricData.metric q B FF a c j z) := by
    rw [sum_four_block_swap]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (Hm i j) (Hm a c)]
  have hphys : actualIntrinsicTransposePairing S circle0 side anchor u chi f F hF
      ((extChartAt (𝓡 4) q).symm z) =
      -((∑ i : Fin 4, ∑ j : Fin 4, Hm i j * inner ℝ (A i z)
        (ordinaryScalarDerivative B ff j z)) +
        2 * (∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
          (Hm i j*Hm a c)*inner ℝ (A i z) (ordinaryTwoDerivative S.metricData.metric q B FF a c j z))) := by
    unfold actualIntrinsicTransposePairing
    simp only [inner_add_right,real_inner_smul_right,Finset.sum_add_distrib,← Finset.mul_sum]
    exact congrArg Neg.neg (congrArg₂ (fun x y : ℝ => x + 2*y) h1 h3)
  dsimp only
  rw [hphys,h0,htwo]
  change _ = actualOrdinaryWeightedTranspose S q A ff FF z
  simp only [actualOrdinaryWeightedTranspose,ordinaryScalarSecondPairing,ordinaryRankTwoSecondPairing]
  dsimp only [Hm,B]
  ring

#print axioms ordinaryInverseMetric_symm
#print axioms actualIntrinsicTransposePairing_ordinary
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTranspose
end

