import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicDivergencePairing
import KnotHolonomy.ContractRevision20261029.ActualScalarTestCovariantReadout
import KnotHolonomy.ContractRevision20261029.ActualPhysicalIntrinsicWeakIdentity

set_option maxHeartbeats 8000000

set_option maxRecDepth 8192

/-! The actual intrinsic maximal pairing in the SAME normal tensor values.
The original inverse Gram matrix appears in every ordered tensor slot,
and only smooth tests are differentiated. The rank-zero and rank-two
source is exactly the original source, with no replacement or H1 premise. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricTraceBasis NativeNormalCoverMetricGram NativeTensorTraceLast
open NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor
open NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open ActualSupportedEndSuspension ActualSupportedEndSource
open ActualNormalIntrinsicPairing ActualNormalIntrinsicDivergencePairing
open ActualScalarTestCovariantReadout ActualPhysicalIntrinsicWeakIdentity

section Finite
variable {I R : Type*} [Fintype I] [AddCommMonoid R]

theorem actualSum_finTwo (f : (Fin 2 → I) → R) :
    (∑ v : Fin 2 → I, f v) = ∑ i : I, ∑ j : I, f ![i,j] := by
  have he (i j : I) : Fin.snoc (fun _ : Fin 1 => i) j = ![i,j] := by
    funext k
    fin_cases k <;> rfl
  simpa only [actualSum_finOne,he] using nativeSum_snoc (p := 1) f
end Finite

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualEndFrame_oneform_pairing_normal
    (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (T U : CovariantTensor S.bundle 1) :
    let q := coverPoint nu (S.atlas.charts s).chart z
    let e := fun i => actualParallelEndFrame S.completion nu z0 side anchor i q
    let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val)⁻¹
    (∑ i : Fin 4, inner ℝ (T q (fun _ => e i)) (U q (fun _ => e i))) =
      ∑ i : Fin 4, ∑ j : Fin 4, H i j *
        inner ℝ (nativeNormalTensorPullback S s T z.val (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
          (nativeNormalTensorPullback S s U z.val (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
  simpa only [actualSum_finOne,Fin.prod_univ_one] using
    actualEndFrame_tensor_pairing_normal S hS z0 side anchor s z hztail T U

include hS in
theorem actualEndFrame_twoform_pairing_normal
    (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (T U : CovariantTensor S.bundle 2) :
    let q := coverPoint nu (S.atlas.charts s).chart z
    let e := fun i => actualParallelEndFrame S.completion nu z0 side anchor i q
    let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val)⁻¹
    (∑ a : Fin 4, ∑ b : Fin 4, inner ℝ (T q ![e a,e b]) (U q ![e a,e b])) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (H a c * H b d) *
        inner ℝ (nativeNormalTensorPullback S s T z.val
          ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b])
          (nativeNormalTensorPullback S s U z.val
            ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d]) := by
  have he (i j : Fin 4) :
      (fun k : Fin 2 => actualParallelEndFrame S.completion nu z0 side anchor (![i,j] k)
        (coverPoint nu (S.atlas.charts s).chart z)) =
      ![actualParallelEndFrame S.completion nu z0 side anchor i (coverPoint nu (S.atlas.charts s).chart z),
        actualParallelEndFrame S.completion nu z0 side anchor j (coverPoint nu (S.atlas.charts s).chart z)] := by
    funext k
    fin_cases k <;> rfl
  simpa only [actualSum_finTwo,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    nativeTrace_twoTuple_map,he] using actualEndFrame_tensor_pairing_normal S hS z0 side anchor s z hztail T U

def actualNormalIntrinsicTransposePairing (s : Completion.Surface disk)
    (alpha : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹;
  -((∑ i : Fin 4, ∑ j : Fin 4, H i j *
      inner ℝ (alpha z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
        (actualReferenceCoverCovariantTensor S hS s f z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j))) +
    2 * ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, (H i j * H a c) *
      inner ℝ (alpha z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
        (actualReferenceCoverCovariantTensor S hS s F z
          ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ c,
            EuclideanSpace.basisFun (Fin 4) ℝ j]))

def actualNormalIntrinsicSourcePairing (s : Completion.Surface disk)
    (b f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (B F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹
  inner ℝ (b z Fin.elim0) (f z Fin.elim0) +
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (H a c * H b d) *
      inner ℝ (B z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b])
        (F z ![EuclideanSpace.basisFun (Fin 4) ℝ c,EuclideanSpace.basisFun (Fin 4) ℝ d])

include hS in
theorem actualIntrinsicTransposePairing_normal
    (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap)) :
    actualIntrinsicTransposePairing S z0 side anchor u chi f F hF
      (coverPoint nu (S.atlas.charts s).chart z) =
    actualNormalIntrinsicTransposePairing S hS s
      (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        z0 side anchor u chi))
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) z0 side anchor u chi
  let f0 := actualSectionZeroTensor S.bundle f
  have hf0 := actualSectionZeroTensor_smooth S.bundle S.adjoint f hf
  have h1 := actualEndFrame_oneform_pairing_normal S hS z0 side anchor s z hztail T
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val f0 hf0)
  have h3 := actualEndFrame_firstTwoTrace_pairing_normal S hS z0 side anchor s z hztail T
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (fun q => (F q).toContinuousMultilinearMap) hF)
  dsimp only at h1 h3
  have hc0 := nativeNormalTensorPullback_covariant S hS s f0 hf0 z
  have hc2 := nativeNormalTensorPullback_covariant S hS s (fun q => (F q).toContinuousMultilinearMap) hF z
  rw [← hc0] at h1
  rw [← hc2] at h3
  have hfread (i : Fin 4) := actualScalarTest_covariant_endFrame S hS z0 side anchor f hf
    (coverPoint nu (S.atlas.charts s).chart z) hztail i
  simp only [f0] at h1
  simp_rw [hfread] at h1
  unfold actualIntrinsicTransposePairing actualNormalIntrinsicTransposePairing
  dsimp only
  simp only [inner_add_right,real_inner_smul_right,Finset.sum_add_distrib,← Finset.mul_sum]
  exact congrArg Neg.neg (congrArg₂ (fun x y : ℝ => x + 2*y) h1 h3)

include hS in
theorem actualIntrinsicSourcePairing_normal
    (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle) :
    actualIntrinsicSourcePairing S z0 side anchor u w chi chiTime f F
      (coverPoint nu (S.atlas.charts s).chart z) =
    actualNormalIntrinsicSourcePairing S s
      (nativeNormalTensorPullback S s (actualSignedEndScalarSource S (if side then 1 else -1)
        side anchor u w chi chiTime))
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (actualSignedEndTwoSource S (if side then 1 else -1)
        z0 side anchor u w chi chiTime))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z.val := by
  have h2 := actualEndFrame_twoform_pairing_normal S hS z0 side anchor s z hztail
    (actualSignedEndTwoSource S (if side then 1 else -1) z0 side anchor u w chi chiTime)
    (fun q => (F q).toContinuousMultilinearMap)
  unfold actualIntrinsicSourcePairing actualNormalIntrinsicSourcePairing
  dsimp only at h2 ⊢
  refine congrArg₂ (fun x y : ℝ => x+y) ?_ h2
  rw [nativeNormalTensorPullback_offAxis,nativeNormalTensorPullback_offAxis,
    LinearIsometryEquiv.inner_map_map,actualSectionZeroTensor_apply]
  exact congrArg (fun v => inner ℝ (actualSignedEndScalarSource S (if side then 1 else -1)
    side anchor u w chi chiTime (coverPoint nu (S.atlas.charts s).chart z) v)
      (f (coverPoint nu (S.atlas.charts s).chart z))) (Subsingleton.elim _ _)

#print axioms actualEndFrame_twoform_pairing_normal
#print axioms actualIntrinsicTransposePairing_normal
#print axioms actualIntrinsicSourcePairing_normal
end KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicReadout
end
