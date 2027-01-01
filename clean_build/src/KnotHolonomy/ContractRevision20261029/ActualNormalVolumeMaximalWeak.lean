import KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalPairingSupport
import KnotHolonomy.ContractRevision20261029.ActualNormalSheetIntegral
import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalMaximalTests

/-! The actual original maximal-domain equation on a genuine normal
sheet, with the literal density, whole source and reference first jet.
Geometry chooses the sheet before any test or rough maximal pair. All
integrability and the sheet injectivity used in the change of variables
are supplied internally from the original data. This is an exact normal
volume identity; expansion into coefficient flux rows is a later step. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualNormalVolumeMaximalWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeCanonicalNormalTensor NativeEndParameterGeometry
open NativeOrbifoldBaseDifferential NativeNormalCoverCovariantTensor NativeCoverCoordinateDifferential
open NativeNormalSurfaceDensityBounds NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open ActualSupportedEndSuspension ActualCompactEndChartTests
open ActualPhysicalMaximalWeakPairing ActualPhysicalMaximalPairingSupport
open ActualNormalSheetIntegral ActualNormalCoordinateLocalInverse ActualNormalPhysicalTestJets
open ActualNormalPhysicalMaximalTests

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Literal change of variables of a scalar physical pairing. -/
def actualNormalSheetPairing (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (f : ASDGeometry.Complement S.completion → ℝ) (z : Model 4) : ℝ :=
  (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    f (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z)

/-- Every actual compact sheet carries the SAME weak equation and both
absolute L1 pairings. No field regularity is added to the maximal graph. -/
theorem actualMaximalGraph_normalSheetWeak_integral
    (s : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (P : Set (Model 4)) (hP : MeasurableSet P)
    (hPoff : P ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) P)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (hCtail : C ⊆ actualPhysicalTailSet S side)
    (himage : C = coverBaseExtension S.bundle (S.atlas.charts s) q₀ '' P)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi)
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z₀
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    let F := actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi
    let G := actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime
    IntegrableOn (actualNormalSheetPairing S s q₀ F) P ∧
    IntegrableOn (actualNormalSheetPairing S s q₀ G) P ∧
    (∫ z in P, actualNormalSheetPairing S s q₀ F z) =
      ∫ z in P, actualNormalSheetPairing S s q₀ G z := by
  dsimp only
  have hL1 := actualPhysicalMaximal_pairings_integrable S hS z₀ side anchor a ha C hC hCend hsupp
    u w chi chiTime hchi hchiTime hcchi
  have hF := hL1.1.mono_set hCtail
  have hG := hL1.2.mono_set hCtail
  have hF' : IntegrableOn
      (actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi)
      (coverBaseExtension S.bundle (S.atlas.charts s) q₀ '' P) S.measure := by
    exact (congrArg (fun V => IntegrableOn
      (actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi) V S.measure)
      himage).mp hF
  have hG' : IntegrableOn (actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime)
      (coverBaseExtension S.bundle (S.atlas.charts s) q₀ '' P) S.measure := by
    exact himage ▸ hG
  refine ⟨(actualAtlasNormalSheet_integrable_iff S hS s q₀ P hP hPoff hinj _).mp hF',
    (actualAtlasNormalSheet_integrable_iff S hS s q₀ P hP hPoff hinj _).mp hG',?_⟩
  have heq := actualMaximalGraph_physicalWeak_compact_integral S hS z₀ side anchor a ha C hC
    hCend hsupp u w chi chiTime hchi hchiTime hcchi hCtail huw hs
  have hTF := actualAtlasNormalSheet_integral S hS s q₀ P hP hPoff hinj
    (actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi)
  have hTG := actualAtlasNormalSheet_integral S hS s q₀ P hP hPoff hinj
    (actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime)
  have hTF' : (∫ q in C,
      actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi q ∂S.measure) =
      ∫ z in P, actualNormalSheetPairing S s q₀
        (actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi) z := by
    calc
      _ = ∫ q in coverBaseExtension S.bundle (S.atlas.charts s) q₀ '' P,
          actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi q ∂S.measure :=
        congrArg (fun V => ∫ q in V,
          actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi q ∂S.measure) himage
      _ = _ := hTF
  have hTG' : (∫ q in C, actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime q ∂S.measure) =
      ∫ z in P, actualNormalSheetPairing S s q₀
        (actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime) z := by
    rw [himage]
    exact hTG
  exact hTF'.symm.trans (heq.trans hTG')

/-- The original geometry supplies an injective sheet first; each normal
test and its physical realization then serve every original maximal pair.
The density and all reference/Levi-Civita first-jet terms are retained. -/
theorem exists_actualNormalVolumeMaximalWeak
    (s : Completion.Surface d) (side : Bool)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (z₀ : Circle) (anchor : physicalEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ z.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      InjOn (ASDGeometry.normalUniformizingCoordinates nu) U ∧
      ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a),
          ∃ (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
            (hCend : C ⊆ physicalEndOpen S.completion side)
            (hsupp : ∀ q, q ∉ C → a q = 0),
            C ⊆ actualPhysicalTailSet S side ∧
            C = (coverBaseExtension S.bundle (S.atlas.charts s)
              (coverPoint nu (S.atlas.charts s).chart z)) '' tsupport T ∧
            (∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
              y.val ∈ U →
              nativeNormalTensorPullback S s a y.val = T y.val ∧
              nativeNormalTensorPullback S s
                (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val a ha) y.val =
                actualReferenceCoverCovariantTensor S hS s T y.val) ∧
            ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
              (chi chiTime : ℝ → ℝ),
              (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime →
              HasCompactSupport chi →
              (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z₀
                (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
              tsupport chi ⊆ Ioi (1 : ℝ) →
              let q₀ := coverPoint nu (S.atlas.charts s).chart z
              let F := actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi
              let G := actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime
              IntegrableOn (actualNormalSheetPairing S s q₀ F) (tsupport T) ∧
              IntegrableOn (actualNormalSheetPairing S s q₀ G) (tsupport T) ∧
              (∫ y in tsupport T, actualNormalSheetPairing S s q₀ F y) =
                ∫ y in tsupport T, actualNormalSheetPairing S s q₀ G y := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨U₁,hU₁,hzU₁,hU₁off,hreal⟩ :=
    exists_actualNormalPhysicalMaximalTests S hS s side z hztail z₀ anchor
  obtain ⟨e,he,hze,hepatch,hecd,heicd⟩ := exists_actualNormalCoordinateDiffeomorph S hS s z
  let U := U₁ ∩ e.source
  have hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    fun _ h => hU₁off h.1
  have hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) U := by
    apply actualNormalUniformizing_injOn_of_coverCoordinates S hS s
      (coverPoint nu (S.atlas.charts s).chart z) U hUoff
    rw [← he]
    exact e.injOn.mono inter_subset_right
  refine ⟨U,hU₁.inter e.open_source,⟨hzU₁,hze⟩,hUoff,hinj,?_⟩
  intro T hT hTc hTs
  obtain ⟨a,ha,C,hC,hCend,hsupp,hCtail,himage,hjets,_⟩ :=
    hreal T hT hTc (hTs.trans inter_subset_left)
  refine ⟨a,ha,C,hC,hCend,hsupp,hCtail,himage,?_,?_⟩
  · intro y hy
    exact hjets y hy.1
  · intro u w chi chiTime hchi hchiTime hcchi huw hs
    exact actualMaximalGraph_normalSheetWeak_integral S hS s
      (coverPoint nu (S.atlas.charts s).chart z) (tsupport T)
      (isClosed_tsupport T).measurableSet (hTs.trans hUoff) (hinj.mono hTs)
      z₀ side anchor a ha C hC hCend hsupp hCtail himage u w chi chiTime hchi hchiTime hcchi huw hs

#print axioms actualMaximalGraph_normalSheetWeak_integral
#print axioms exists_actualNormalVolumeMaximalWeak
end KnotHolonomy.ContractRevision20261029.ActualNormalVolumeMaximalWeak
end
