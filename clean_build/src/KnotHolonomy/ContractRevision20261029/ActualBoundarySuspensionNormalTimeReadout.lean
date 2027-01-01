import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalTime
import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicReadout

/-! Exact normal readout of the SAME physical covariant time test. The
time vector is pulled back by the actual inverse covering differential
at each point. It is never replaced by a fixed or frozen frame vector. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionNormalTimeReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndTranslation
open NativeEndParameterGeometry NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeFirstJetCurvature NativeWeakCurvatureConstruction NativeCanonicalNormalTensor
open NativeNormalCoverCovariantTensor NativeNormalCoverMetricGram
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open ActualEndSmoothTestReadout ActualEndSignedL2Readback ActualSupportedEndSuspension
open ActualBoundarySuspensionPhysicalTime ActualNormalTransposeCovariantPairing
open ActualNormalIntrinsicReadout ActualNormalFirstJetCoordinates

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

theorem actualEndSignedTestReadout_inner (c : ℝ) (hc : c*c=1)
    (a b : CovariantTensor S.bundle 1) (p : NativeEndProduct K side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let q := nativeProductEndPoint S.completion side p
    let e := fun i => actualParallelEndFrame S.completion nu z0 side anchor i q
    inner ℝ (actualEndSignedTestReadout S.bundle nu z0 c side a p)
      (actualEndSignedTestReadout S.bundle nu z0 c side b p) =
      ∑ i : Fin 4, inner ℝ (a q (fun _ => e i)) (b q (fun _ => e i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  dsimp only
  change inner ℝ
    (actualScalarSignCoordinates c (actualOneFormCoordinates S.completion nu z0 side
      (p.1.val,p.2) _ S.bundle (oneFormLinear a (nativeProductEndPoint S.completion side p))))
    (actualScalarSignCoordinates c (actualOneFormCoordinates S.completion nu z0 side
      (p.1.val,p.2) _ S.bundle (oneFormLinear b (nativeProductEndPoint S.completion side p)))) = _
  rw [actualScalarSignCoordinates_inner c hc,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change inner ℝ
    (nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) _
      (oneFormLinear a (nativeProductEndPoint S.completion side p)
        (actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) _ i)))
    (nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) _
      (oneFormLinear b (nativeProductEndPoint S.completion side p)
        (actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) _ i))) = _
  rw [LinearIsometryEquiv.inner_map_map,oneFormLinear_apply,oneFormLinear_apply,
    actualParallelEndFrame_atPoint]

include hS in
theorem actualBoundarySuspensionMetricPairing_originalFiber
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (a : CovariantTensor S.bundle 1) (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let alpha := actualSignedBoundarySuspension S (if side then 1 else -1) z0 side anchor u chi
    let e := fun i => actualParallelEndFrame S.completion nu z0 side anchor i q
    actualBoundarySuspensionMetricPairing S z0 side anchor u chi a q =
      ∑ i : Fin 4, inner ℝ (alpha q (fun _ => e i)) (a q (fun _ => e i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨p,ht,rfl⟩ := hq
  dsimp only
  have hc : (if side then (1 : ℝ) else -1)*(if side then 1 else -1)=1 := by cases side <;> norm_num
  have hr := actualSignedBoundarySuspension_readback S hS (if side then 1 else -1) hc
    z0 side anchor u chi p ht
  rw [actualBoundarySuspensionMetricPairing_atPoint S hS z0 side anchor u chi a p ht]
  change inner ℝ (chi p.2.val • u p.1) _ = _
  rw [← hr]
  exact actualEndSignedTestReadout_inner S z0 side anchor _ hc _ a p

/-- Literal pullback of the actual time contraction, at every off-axis
normal point and every actual second-slot vector. -/
theorem actualPhysicalCovariantTimeTest_normal
    (s : Completion.Surface disk) (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4) :
    nativeNormalTensorPullback S s (actualPhysicalCovariantTimeTest S z0 side anchor a)
        z.val (fun _ => v) =
      actualReferenceCoverCovariantTensor S hS s (nativeNormalTensorPullback S s a) z.val
        ![actualNormalEndFrameVector S hS s z0 side anchor z 0,v] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [← actualFirstJet_normal_model_covariant S hS s a ha z,
    nativeNormalTensorPullback_offAxis,nativeNormalTensorPullback_offAxis]
  rw [actualPhysicalCovariantTimeTest_apply]
  apply congrArg ((S.atlas.charts s).fiberIsometry z)
  congr 1
  funext i
  fin_cases i
  · exact (actualNormalVectorPreimage_apply S hS s z _).symm
  · rfl

include hS in
theorem actualBoundarySuspensionMetricPairing_normal
    (s : Completion.Surface disk)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (a : CovariantTensor S.bundle 1)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    let alpha := actualSignedBoundarySuspension S (if side then 1 else -1) z0 side anchor u chi
    let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val)⁻¹
    actualBoundarySuspensionMetricPairing S z0 side anchor u chi a
        (coverPoint nu (S.atlas.charts s).chart z) =
      ∑ i : Fin 4, ∑ j : Fin 4, H i j *
        inner ℝ (nativeNormalTensorPullback S s alpha z.val
          (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
          (nativeNormalTensorPullback S s a z.val (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
  dsimp only
  exact (actualBoundarySuspensionMetricPairing_originalFiber S hS z0 side anchor
    u chi a _ hztail).trans
    (actualEndFrame_oneform_pairing_normal S hS z0 side anchor s z hztail _ a)

theorem actualBoundarySuspensionTimePairing_normal
    (s : Completion.Surface disk)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    let alpha := actualSignedBoundarySuspension S (if side then 1 else -1) z0 side anchor u chi
    let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val)⁻¹
    actualBoundarySuspensionMetricPairing S z0 side anchor u chi
        (actualPhysicalCovariantTimeTest S z0 side anchor a)
        (coverPoint nu (S.atlas.charts s).chart z) =
      ∑ i : Fin 4, ∑ j : Fin 4, H i j *
        inner ℝ (nativeNormalTensorPullback S s alpha z.val
          (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
          (actualReferenceCoverCovariantTensor S hS s (nativeNormalTensorPullback S s a) z.val
            ![actualNormalEndFrameVector S hS s z0 side anchor z 0,EuclideanSpace.basisFun (Fin 4) ℝ j]) := by
  dsimp only
  rw [actualBoundarySuspensionMetricPairing_normal S hS z0 side anchor s u chi _ z hztail]
  simp_rw [actualPhysicalCovariantTimeTest_normal S hS z0 side anchor s a ha z]

#print axioms actualPhysicalCovariantTimeTest_normal
#print axioms actualBoundarySuspensionMetricPairing_normal
#print axioms actualBoundarySuspensionTimePairing_normal
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionNormalTimeReadout
end
