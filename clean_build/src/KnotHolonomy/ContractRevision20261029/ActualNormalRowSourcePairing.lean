import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicWeakIntegral
import KnotHolonomy.ContractRevision20261029.ActualNormalFourSourceL2
import KnotHolonomy.ContractRevision20261029.ActualNormalRowTestModels

/-! The actual rank-zero/rank-two source paired with a normalized row
test is exactly the original four-row source paired with the unnormalized
test. Ordered tensor contraction, the scalar minus sign, doubled
selfdual source and the original positive nu*rho are all retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRowSourcePairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeMetricCoordinates
open NativeProductEndSmoothOneForm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualNormalIntrinsicPairing ActualNormalIntrinsicReadout ActualNormalIntrinsicWeakIntegral
open ActualPhysicalIntrinsicSource ActualPhysicalIntrinsicWeakIdentity
open ActualSupportedEndSuspension ActualSupportedEndSource ActualScalarTestCovariantReadout
open ActualNormalDualRowTests ActualNormalFourSourceL2 ActualNormalRowTestModels
open ActualSelfDualMetricDualPairing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualEndFrame_twoform_pairing_metric
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (T U : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (Fiber S.bundle q)) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      inner ℝ (T ![actualParallelEndFrame S.completion nu circle0 side anchor i q,
        actualParallelEndFrame S.completion nu circle0 side anchor j q])
        (U ![actualParallelEndFrame S.completion nu circle0 side anchor i q,
          actualParallelEndFrame S.completion nu circle0 side anchor j q])) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        inner ℝ (T ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q j])
          (U ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q j]) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have h1 := actualEndFrame_tensor_pairing_in_basis S hS circle0 side anchor q hq
    (actualMetricBasis S.metricData.metric q) T U
  have h2 := actualMetricFrame_tensor_pairing_in_basis S.metricData.metric q
    (actualMetricBasis S.metricData.metric q) T U
  have he (e : Fin 4 → TangentSpace (𝓡 4) q) (i j : Fin 4) :
      (fun k : Fin 2 => e (![i,j] k)) = ![e i,e j] := by
    funext k
    fin_cases k <;> rfl
  have he' (i j : Fin 4) :
      (fun k : Fin 2 => actualParallelEndFrame S.completion nu circle0 side anchor (![i,j] k) q) =
        ![actualParallelEndFrame S.completion nu circle0 side anchor i q,
          actualParallelEndFrame S.completion nu circle0 side anchor j q] := by
    funext k
    fin_cases k <;> rfl
  simpa only [actualSum_finTwo,he,he'] using h1.trans h2.symm

include hS in
theorem actualSignedEndTwoSource_selfDualAt
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side) :
    ∃ B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] Fiber S.bundle q,
      B.toContinuousMultilinearMap =
        actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime q ∧
      ASDGeometry.hodgeAt S.completion S.metricData.metric q B = B := by
  obtain ⟨p,ht,rfl⟩ := hq
  exact ⟨actualFullSourceTwoFormAt S hS circle0 side u w chi chiTime p ht,
    actualFullSourceTwoFormAt_eq_original S hS circle0 side anchor u w chi chiTime p ht,
    actualFullSourceTwoFormAt_selfDual S hS circle0 side u w chi chiTime p ht⟩

include hS circle0 anchor in
theorem actualNormalIntrinsicSourcePairing_row
    (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (b : CovariantTensor S.bundle 0) (T : CovariantTensor S.bundle 2)
    (B : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (hBT : B.toContinuousMultilinearMap = T (coverPoint nu (S.atlas.charts s).chart z))
    (hB : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (coverPoint nu (S.atlas.charts s).chart z) B = B)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle) (r : Fin 4) (xi : AdjointModel)
    (hf : f (coverPoint nu (S.atlas.charts s).chart z) = actualNormalRowScalarTest S s z r xi)
    (hF : F (coverPoint nu (S.atlas.charts s).chart z) = actualNormalRowTwoTest S s z0 z r xi) :
    actualNormalIntrinsicSourcePairing S s (nativeNormalTensorPullback S s b)
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s T)
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z.val =
      inner ℝ (actualNormalTensorSourceRows S s z0 (nativeNormalTensorPullback S s b)
        (nativeNormalTensorPullback S s T) r z.val) xi := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hnormal := actualEndFrame_twoform_pairing_normal S hS circle0 side anchor s z hztail
    T (fun q => (F q).toContinuousMultilinearMap)
  dsimp only at hnormal
  have hrows : actualNormalTensorSourceRows S s z0 (nativeNormalTensorPullback S s b)
      (nativeNormalTensorPullback S s T) r z.val =
      actualNormalSourceFourRows S s z0 z (b (coverPoint nu (S.atlas.charts s).chart z) Fin.elim0) B r := by
    refine Fin.cases ?_ (fun k => ?_) r
    · simp only [actualNormalTensorSourceRows,actualNormalSourceFourRows,Fin.cases_zero,
        nativeNormalTensorPullback_offAxis]
      congr 2
      congr 1
      exact Subsingleton.elim _ _
    · simp only [actualNormalTensorSourceRows,actualNormalSourceFourRows,Fin.cases_succ,
        nativeNormalTensorPullback_offAxis,← hBT,map_smul]
      congr 2
      apply congrArg B
      funext i
      fin_cases i <;> rfl
  rw [hrows]
  unfold actualNormalIntrinsicSourcePairing
  dsimp only
  rw [← hnormal,actualEndFrame_twoform_pairing_metric S hS circle0 side anchor _ hztail]
  rw [nativeNormalTensorPullback_offAxis,nativeNormalTensorPullback_offAxis,
    LinearIsometryEquiv.inner_map_map,actualSectionZeroTensor_apply]
  have hnil : (fun j : Fin 0 => coverTangent nu (S.atlas.charts s).chart z (Fin.elim0 j)) = Fin.elim0 :=
    Subsingleton.elim _ _
  rw [hnil,hf,hF,← hBT]
  exact actualNormalRowTest_source_pairing S s z0 z _ B hB r xi

include hS in
theorem actualNormalEndIntrinsicSourcePairing_row
    (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (r : Fin 4) (psi : Model 4 → AdjointModel)
    (hf : f (coverPoint nu (S.atlas.charts s).chart z) =
      actualNormalRowScalarTest S s z r (actualNormalDensityNormalizedTest S s psi z.val))
    (hF : F (coverPoint nu (S.atlas.charts s).chart z) =
      actualNormalRowTwoTest S s z0 z r (actualNormalDensityNormalizedTest S s psi z.val)) :
    actualNormalEndIntrinsicSourcePairing S circle0 side anchor s u w chi chiTime f F z.val =
      inner ℝ (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
        circle0 side anchor u w chi chiTime r z.val) (psi z.val) := by
  obtain ⟨B,hBT,hB⟩ := actualSignedEndTwoSource_selfDualAt S hS circle0 side anchor
    u w chi chiTime _ hztail
  have h := actualNormalIntrinsicSourcePairing_row S hS circle0 side anchor s z0 z hztail
    (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime)
    (actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime)
    B hBT hB f F r (actualNormalDensityNormalizedTest S s psi z.val) hf hF
  unfold actualNormalEndIntrinsicSourcePairing
  rw [h]
  change actualNormalFullDensity S s z.val *
    inner ℝ (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
      circle0 side anchor u w chi chiTime r z.val)
      ((actualNormalFullDensity S s z.val)⁻¹ • psi z.val) = _
  rw [real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (actualNormalFullDensity_pos S hS s z.val).ne',one_mul]

#print axioms actualEndFrame_twoform_pairing_metric
#print axioms actualSignedEndTwoSource_selfDualAt
#print axioms actualNormalIntrinsicSourcePairing_row
#print axioms actualNormalEndIntrinsicSourcePairing_row
end KnotHolonomy.ContractRevision20261029.ActualNormalRowSourcePairing
end
