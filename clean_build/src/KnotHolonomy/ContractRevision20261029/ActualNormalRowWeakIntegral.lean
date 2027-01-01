import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCompactSupport

/-! The ORIGINAL maximal graph equation tested by the realized normal
row tests. The literal physical scalar/selfdual tests are restricted to
their chosen normal sheet only after the original weak equation is
applied. Both pairings are absolutely L1 on full model volume. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRowWeakIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor
open NativeFredholm NativeOrbifoldBaseDifferential NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualSupportedEndSuspension ActualScalarTestCovariantReadout
open ActualNormalIntrinsicReadout ActualNormalIntrinsicWeakIntegral
open ActualNormalDualRowTests ActualNormalFourSourceL2 ActualNormalRowTestModels
open ActualNormalRowSourcePairing ActualNormalRowTestLocalization
open ActualNormalCompactTestPullback ActualNormalTransposeCompactSupport

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualMaximalGraph_normalRow_integral
    (s : Completion.Surface disk) (z0 : Model 4) (q0 : ASDGeometry.Complement S.completion)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) U)
    (hUtail : ∀ y ∈ U, coverBaseExtension S.bundle (S.atlas.charts s) q0 y ∈ actualPhysicalTailSet S side)
    (Z : ASDConfiguration.VectorField (G := S.completion))
    (hZ : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Z q⟩ : TangentBundle (𝓡 4) _)))
    (hZgerm : ∀ y ∈ U, Z =ᶠ[𝓝 (coverBaseExtension S.bundle (S.atlas.charts s) q0 y)]
      actualParallelEndFrame S.completion nu circle0 side anchor 0)
    (r : Fin 4) (psi : Model 4 → AdjointModel)
    (hc : HasCompactSupport psi) (hs : tsupport psi ⊆ U)
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap))
    (hself : ∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hfC : ∀ q ∉ C, f q = 0) (hFC : ∀ q ∉ C, F q = 0)
    (himage : C = coverBaseExtension S.bundle (S.atlas.charts s) q0 '' tsupport psi)
    (hread : ∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart, y.val ∈ U →
      f (coverPoint nu (S.atlas.charts s).chart y) =
        actualNormalRowScalarTest S s y r (actualNormalDensityNormalizedTest S s psi y.val) ∧
      F (coverPoint nu (S.atlas.charts s).chart y) =
        actualNormalRowTwoTest S s z0 y r (actualNormalDensityNormalizedTest S s psi y.val))
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi)
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hschi : tsupport chi ⊆ Ioi (1 : ℝ)) :
    let A := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
      circle0 side anchor u chi)
    let fU := actualNormalSheetTensorTest S s U (actualSectionZeroTensor S.bundle f)
    let FU := actualNormalSheetTensorTest S s U (fun q => (F q).toContinuousMultilinearMap)
    Integrable (actualNormalWeightedTransposePairing S hS s A fU FU) ∧
      Integrable (fun z => inner ℝ (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
        circle0 side anchor u w chi chiTime r z) (psi z)) ∧
      (∫ z, actualNormalWeightedTransposePairing S hS s A fU FU z) =
        ∫ z, inner ℝ (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
          circle0 side anchor u w chi chiTime r z) (psi z) := by
  let b := coverBaseExtension S.bundle (S.atlas.charts s) q0
  let P := tsupport psi
  let A := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
    circle0 side anchor u chi)
  let fU := actualNormalSheetTensorTest S s U (actualSectionZeroTensor S.bundle f)
  let FU := actualNormalSheetTensorTest S s U (fun q => (F q).toContinuousMultilinearMap)
  let L := actualNormalWeightedTransposePairing S hS s A fU FU
  let R := fun z => inner ℝ (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
    circle0 side anchor u w chi chiTime r z) (psi z)
  change Integrable L ∧ Integrable R ∧ (∫ z, L z) = ∫ z, R z
  have hCU : C ⊆ b '' U := by rw [himage]; exact image_mono hs
  have htail : b '' U ⊆ actualPhysicalTailSet S side := by
    rintro q ⟨y,hy,rfl⟩
    exact hUtail y hy
  have hgerm : ∀ q ∈ b '' U, Z =ᶠ[𝓝 q] actualParallelEndFrame S.completion nu circle0 side anchor 0 := by
    rintro q ⟨y,hy,rfl⟩
    exact hZgerm y hy
  have hw := actualMaximalGraph_normalIntrinsic_compact_integral S hS circle0 side anchor s q0
    P hc.isCompact.measurableSet (hs.trans hUoff) (hinj.mono hs) Z hZ (b '' U) htail hgerm
    f hf F hF hself C hC hCU hfC hFC himage u w chi chiTime hchi hchiTime hcchi huw hschi
  have htests := actualNormalRowTests_sheet_contDiff S s z0 U hU hUoff r psi hc hs f hf F hF hread
  have hLeq : actualNormalEndIntrinsicTransposePairing S hS circle0 side anchor s u chi f F =ᵐ[volume.restrict P] L := by
    filter_upwards [ae_restrict_mem hc.isCompact.measurableSet] with z hz
    have hzU := hs hz
    unfold actualNormalEndIntrinsicTransposePairing
    change actualNormalFullDensity S s z * actualNormalIntrinsicTransposePairing S hS s A
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z = L z
    dsimp only [L,actualNormalWeightedTransposePairing,actualNormalIntrinsicTransposePairing,fU,FU]
    rw [actualNormalSheetTensorTest_covariant S hS s U hU _ z hzU,
      actualNormalSheetTensorTest_covariant S hS s U hU _ z hzU]
  have hReq : actualNormalEndIntrinsicSourcePairing S circle0 side anchor s u w chi chiTime f F =ᵐ[volume.restrict P] R := by
    filter_upwards [ae_restrict_mem hc.isCompact.measurableSet] with z hz
    have hzU := hs hz
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hUoff hzU⟩
    have hzTail : coverPoint nu (S.atlas.charts s).chart zz ∈ actualPhysicalTailSet S side := by
      rw [← coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 zz]
      exact hUtail z hzU
    exact actualNormalEndIntrinsicSourcePairing_row S hS circle0 side anchor s z0 zz hzTail
      u w chi chiTime f F r psi (hread zz hzU).1 (hread zz hzU).2
  have hLi : IntegrableOn L P := hw.1.congr hLeq
  have hRi : IntegrableOn R P := hw.2.1.congr hReq
  have hLint := actualNormalWeightedTransposePairing_integral S hS s A fU FU P
    htests.1.2.2 htests.2.2.2 hLi
  have hRzero : ∀ z, z ∉ P → R z = 0 := by
    intro z hz
    dsimp only [R]
    rw [image_eq_zero_of_notMem_tsupport hz,inner_zero_right]
  have hRint : (∫ z in P, R z) = ∫ z, R z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hRzero
  refine ⟨hLint.1,hRi.integrable_of_forall_notMem_eq_zero hRzero,?_⟩
  exact hLint.2.symm.trans ((integral_congr_ae hLeq).symm.trans
    (hw.2.2.trans ((integral_congr_ae hReq).trans hRint)))

#print axioms actualMaximalGraph_normalRow_integral
end KnotHolonomy.ContractRevision20261029.ActualNormalRowWeakIntegral
end
