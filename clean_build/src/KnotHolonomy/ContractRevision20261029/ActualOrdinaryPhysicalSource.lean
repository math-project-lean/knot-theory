import KnotHolonomy.ContractRevision20261029.ActualOrdinaryIntrinsicReadout

/-! The full actual signed scalar and two-form maximal source, with
the original ordinary chart density. The scalar source is retained and
no condition is imposed on a representative of the rough maximal pair. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryRankTwoGreen
open ActualOrdinaryIntrinsicPairing ActualOrdinaryIntrinsicReadout
open ActualScalarTestCovariantReadout ActualPhysicalIntrinsicWeakIdentity
open ActualNormalIntrinsicReadout ActualSupportedEndSuspension ActualSupportedEndSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryWeightedSource (q : ASDGeometry.Complement S.completion)
    (b f : Model 4 → AdjointModel)
    (B F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let H := ordinaryInverseMetric S.metricData.metric q z
  exact ordinaryVolumeDensity S.metricData.metric q z *
    (inner ℝ (b z) (f z) + ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (H a c*H b d)*inner ℝ (B a b z) (F c d z))

include hS in
theorem actualIntrinsicSourcePairing_ordinary
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ordinaryVolumeDensity S.metricData.metric q z *
      actualIntrinsicSourcePairing S circle0 side anchor u w chi chiTime f F
        ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryWeightedSource S q
        (ordinaryTensorCoefficient S q (actualSignedEndScalarSource S (if side then 1 else -1)
          side anchor u w chi chiTime) Fin.elim0)
        (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0)
        (fun a b => ordinaryTensorCoefficient S q (actualSignedEndTwoSource S (if side then 1 else -1)
          circle0 side anchor u w chi chiTime) ![a,b])
        (fun c d => ordinaryTensorCoefficient S q (fun x => (F x).toContinuousMultilinearMap) ![c,d]) z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let x := (extChartAt (𝓡 4) q).symm z
  let b0 := actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime
  let B2 := actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime
  let f0 := actualSectionZeroTensor S.bundle f
  let F2 : CovariantTensor S.bundle 2 := fun x => (F x).toContinuousMultilinearMap
  have h2 := actualEndFrame_twoform_pairing_ordinary S hS circle0 side anchor q z hz hztail B2 F2
  dsimp only at h2
  have h0 : inner ℝ (b0 x Fin.elim0) (f x) =
      inner ℝ (ordinaryTensorCoefficient S q b0 Fin.elim0 z)
        (ordinaryTensorCoefficient S q f0 Fin.elim0 z) := by
    rw [ordinaryTensorCoefficient_isometry S q b0 Fin.elim0 z hz,
      ordinaryTensorCoefficient_isometry S q f0 Fin.elim0 z hz,LinearIsometryEquiv.inner_map_map]
    change inner ℝ (b0 x Fin.elim0) (f x) =
      inner ℝ (b0 x (fun i => chartFrame q z (Fin.elim0 i))) (f x)
    exact congrArg (fun v => inner ℝ (b0 x v) (f x)) (Subsingleton.elim _ _)
  unfold actualOrdinaryWeightedSource
  congr 1
  unfold actualIntrinsicSourcePairing
  exact congrArg₂ (fun a b : ℝ => a+b) h0 h2

#print axioms actualIntrinsicSourcePairing_ordinary
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalSource
end

