import KnotHolonomy.ContractRevision20261029.ActualNormalCompactTestPullback

/-! The realized row tests give smooth compact normal scalar and
rank-two tests on the SAME injective sheet. Only tests are localized;
their original values and covariant first tensors on the sheet remain
unchanged. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRowTestLocalization
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor
open ActualNormalDualRowTests ActualNormalRowTestModels ActualNormalCompactTestPullback
open ActualSelfDualMetricDualPairing ActualScalarTestCovariantReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem actualNormalRowScalarTest_zero (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (r : Fin 4) :
    actualNormalRowScalarTest S s z r 0 = 0 := by
  refine Fin.cases ?_ (fun _ => rfl) r
  simp [actualNormalRowScalarTest]

theorem actualNormalRowTwoTest_zero (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (r : Fin 4) :
    actualNormalRowTwoTest S s z0 z r 0 = 0 := by
  refine Fin.cases rfl (fun k => ?_) r
  have hz (A : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)
      [⋀^Fin 2]→L[ℝ] ℝ) : A.smulRight (0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    change (A v) • (0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) = 0
    exact smul_zero _
  simp only [actualNormalRowTwoTest,Fin.cases_succ,actualSelfDualMetricDualWedge,
    actualMetricDualWedge,map_zero,hz,
    nativeHodgeAt_zero,add_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  change (1/2 : ℝ) • (0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) = 0
  exact smul_zero _

theorem actualNormalDensityNormalizedTest_zero (s : Completion.Surface disk)
    (psi : Model 4 → AdjointModel) (z : Model 4) (hz : z ∉ tsupport psi) :
    actualNormalDensityNormalizedTest S s psi z = 0 := by
  simp only [actualNormalDensityNormalizedTest,image_eq_zero_of_notMem_tsupport hz,smul_zero]

theorem actualNormalRowTests_sheet_contDiff
    (s : Completion.Surface disk) (z0 : Model 4) (U : Set (Model 4))
    (hU : IsOpen U)
    (hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (psi : Model 4 → AdjointModel)
    (hc : HasCompactSupport psi) (hs : tsupport psi ⊆ U)
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap))
    (hread : ∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart, y.val ∈ U →
      f (coverPoint nu (S.atlas.charts s).chart y) =
        actualNormalRowScalarTest S s y r (actualNormalDensityNormalizedTest S s psi y.val) ∧
      F (coverPoint nu (S.atlas.charts s).chart y) =
        actualNormalRowTwoTest S s z0 y r (actualNormalDensityNormalizedTest S s psi y.val)) :
    (ContDiff ℝ ∞ (actualNormalSheetTensorTest S s U (actualSectionZeroTensor S.bundle f)) ∧
      HasCompactSupport (actualNormalSheetTensorTest S s U (actualSectionZeroTensor S.bundle f)) ∧
      tsupport (actualNormalSheetTensorTest S s U (actualSectionZeroTensor S.bundle f)) ⊆ tsupport psi) ∧
    (ContDiff ℝ ∞ (actualNormalSheetTensorTest S s U (fun q => (F q).toContinuousMultilinearMap)) ∧
      HasCompactSupport (actualNormalSheetTensorTest S s U (fun q => (F q).toContinuousMultilinearMap)) ∧
      tsupport (actualNormalSheetTensorTest S s U (fun q => (F q).toContinuousMultilinearMap)) ⊆ tsupport psi) := by
  constructor
  · apply actualNormalSheetTensorTest_contDiff S s U (tsupport psi) hU hUoff hc.isCompact hs
      (actualSectionZeroTensor S.bundle f) (actualSectionZeroTensor_smooth S.bundle S.adjoint f hf)
    intro y hy hyP
    apply ContinuousMultilinearMap.ext
    intro v
    rw [actualSectionZeroTensor_apply,(hread y hy).1,actualNormalDensityNormalizedTest_zero S s psi y.val hyP,
      actualNormalRowScalarTest_zero S s y r]
    rfl
  · apply actualNormalSheetTensorTest_contDiff S s U (tsupport psi) hU hUoff hc.isCompact hs
      (fun q => (F q).toContinuousMultilinearMap) hF
    intro y hy hyP
    rw [(hread y hy).2,actualNormalDensityNormalizedTest_zero S s psi y.val hyP,
      actualNormalRowTwoTest_zero S s z0 y r]
    rfl

#print axioms actualNormalRowScalarTest_zero
#print axioms actualNormalRowTwoTest_zero
#print axioms actualNormalRowTests_sheet_contDiff
end KnotHolonomy.ContractRevision20261029.ActualNormalRowTestLocalization
end
