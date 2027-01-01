import KnotHolonomy.ContractRevision20261029.ActualOrdinaryIntrinsicPairing

/-! Ordered rank-two and first-two-slot divergence pairings in the
SAME original ordinary chart. These are actual physical end-frame
identities for arbitrary tensors, before any regularity is imposed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryIntrinsicReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryRankTwoGreen ActualOrdinaryIntrinsicPairing
open ActualNormalIntrinsicReadout ActualNormalIntrinsicDivergencePairing ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

include hS in
theorem actualEndFrame_twoform_pairing_ordinary
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (T U : CovariantTensor S.bundle 2) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let x := (extChartAt (𝓡 4) q).symm z
    let e := fun i => actualParallelEndFrame S.completion nu circle0 side anchor i x
    let H := ordinaryInverseMetric S.metricData.metric q z
    (∑ a : Fin 4, ∑ b : Fin 4, inner ℝ (T x ![e a,e b]) (U x ![e a,e b])) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (H a c * H b d) *
        inner ℝ (ordinaryTensorCoefficient S q T ![a,b] z)
          (ordinaryTensorCoefficient S q U ![c,d] z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have he (i j : Fin 4) :
      (fun k : Fin 2 => actualParallelEndFrame S.completion nu circle0 side anchor (![i,j] k)
        ((extChartAt (𝓡 4) q).symm z)) =
      ![actualParallelEndFrame S.completion nu circle0 side anchor i ((extChartAt (𝓡 4) q).symm z),
        actualParallelEndFrame S.completion nu circle0 side anchor j ((extChartAt (𝓡 4) q).symm z)] := by
    funext k
    fin_cases k <;> rfl
  simpa only [actualSum_finTwo,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,he] using
    actualEndFrame_tensor_pairing_ordinary S hS circle0 side anchor q z hz hztail T U

include hS in
theorem actualEndFrame_firstTwoTrace_pairing_ordinary
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (T : CovariantTensor S.bundle 1) (J : CovariantTensor S.bundle 3) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let x := (extChartAt (𝓡 4) q).symm z
    let e := fun i => actualParallelEndFrame S.completion nu circle0 side anchor i x
    let H := ordinaryInverseMetric S.metricData.metric q z
    (∑ i : Fin 4, inner ℝ (T x (fun _ => e i)) (∑ d : Fin 4, J x ![e d,e d,e i])) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
        (H i j * H a c) * inner ℝ
          (ordinaryTensorCoefficient S q T (fun _ => i) z)
          (ordinaryTensorCoefficient S q J ![a,c,j] z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  dsimp only
  rw [actualEndFrame_firstTwoTrace_pairing_in_basis S hS circle0 side anchor _ hztail
    (actualFixedChartTangentBasis q z hz.1)]
  simp only [actualFixedChartTangentBasis_gram,actualFixedChartTangentBasis_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  rw [ordinaryTensorCoefficient_isometry S q T (fun _ => i) z hz,
    ordinaryTensorCoefficient_isometry S q J ![a,c,j] z hz,LinearIsometryEquiv.inner_map_map]
  congr 1
  apply congrArg (J ((extChartAt (𝓡 4) q).symm z))
  funext k
  fin_cases k <;> rfl

#print axioms actualEndFrame_twoform_pairing_ordinary
#print axioms actualEndFrame_firstTwoTrace_pairing_ordinary
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryIntrinsicReadout
end

