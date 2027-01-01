import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicReadout
import KnotHolonomy.ContractRevision20261029.ActualNormalVolumeMaximalWeak

/-! Literal normal nu*rho weak identity of the original maximal graph.
The test support lies in an actual injective normal sheet and a common
parallel-time patch. Original normal tensor values and rank-zero/rank-two
sources are retained, with both absolute L1 statements. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicWeakIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeCanonicalNormalTensor NativeNormalChartVolume
open NativeOrbifoldBaseDifferential
open NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualSupportedEndSuspension ActualSupportedEndSource ActualScalarTestCovariantReadout
open ActualNormalIntrinsicReadout ActualPhysicalIntrinsicWeakIdentity
open ActualNormalSheetIntegral ActualNormalVolumeMaximalWeak

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualNormalEndIntrinsicTransposePairing (s : Completion.Surface disk)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle) (z : Model 4) : ℝ :=
  (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    actualNormalIntrinsicTransposePairing S hS s
      (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        z0 side anchor u chi))
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z

def actualNormalEndIntrinsicSourcePairing (s : Completion.Surface disk)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle) (z : Model 4) : ℝ :=
  (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    actualNormalIntrinsicSourcePairing S s
      (nativeNormalTensorPullback S s (actualSignedEndScalarSource S (if side then 1 else -1)
        side anchor u w chi chiTime))
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (actualSignedEndTwoSource S (if side then 1 else -1)
        z0 side anchor u w chi chiTime))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z

/-- This is the original maximal-domain equation after literal change
of variables. Only smooth target tests are differentiated. -/
theorem actualMaximalGraph_normalIntrinsic_compact_integral
    (s : Completion.Surface disk) (q0 : ASDGeometry.Complement S.completion)
    (P : Set (Model 4)) (hP : MeasurableSet P)
    (hPoff : P ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) P)
    (Z : ASDConfiguration.VectorField (G := S.completion))
    (hZ : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) _)))
    (U : Set (ASDGeometry.Complement S.completion)) (hUtail : U ⊆ actualPhysicalTailSet S side)
    (hZgerm : ∀ q ∈ U, Z =ᶠ[𝓝 q] actualParallelEndFrame S.completion nu z0 side anchor 0)
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap))
    (hself : ∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C) (hCU : C ⊆ U)
    (hfC : ∀ q ∉ C, f q = 0) (hFC : ∀ q ∉ C, F q = 0)
    (himage : C = coverBaseExtension S.bundle (S.atlas.charts s) q0 '' P)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi)
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    IntegrableOn (actualNormalEndIntrinsicTransposePairing S hS z0 side anchor s u chi f F) P ∧
    IntegrableOn (actualNormalEndIntrinsicSourcePairing S z0 side anchor s u w chi chiTime f F) P ∧
    (∫ z in P, actualNormalEndIntrinsicTransposePairing S hS z0 side anchor s u chi f F z) =
      ∫ z in P, actualNormalEndIntrinsicSourcePairing S z0 side anchor s u w chi chiTime f F z := by
  let TP := actualIntrinsicTransposePairing S z0 side anchor u chi f F hF
  let SP := actualIntrinsicSourcePairing S z0 side anchor u w chi chiTime f F
  have hw := actualMaximalGraph_intrinsic_compact_integral S hS z0 side anchor Z hZ U hUtail hZgerm
    f hf F hF hself C hC hCU hfC hFC u w chi chiTime hchi hchiTime hcchi huw hs
  have hTP : IntegrableOn TP (coverBaseExtension S.bundle (S.atlas.charts s) q0 '' P) S.measure := by
    rw [← himage]
    exact hw.1
  have hSP : IntegrableOn SP (coverBaseExtension S.bundle (S.atlas.charts s) q0 '' P) S.measure := by
    rw [← himage]
    exact hw.2.1
  have hTnormal := (actualAtlasNormalSheet_integrable_iff S hS s q0 P hP hPoff hinj TP).mp hTP
  have hSnormal := (actualAtlasNormalSheet_integrable_iff S hS s q0 P hP hPoff hinj SP).mp hSP
  have hpoint (z : Model 4) (hz : z ∈ P) :
      coverPoint nu (S.atlas.charts s).chart ⟨z,hPoff hz⟩ ∈ actualPhysicalTailSet S side := by
    apply hUtail
    apply hCU
    rw [himage]
    exact ⟨z,hz,coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 ⟨z,hPoff hz⟩⟩
  have hTeq : (fun z => (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
      TP (coverBaseExtension S.bundle (S.atlas.charts s) q0 z)) =ᵐ[volume.restrict P]
        actualNormalEndIntrinsicTransposePairing S hS z0 side anchor s u chi f F := by
    filter_upwards [ae_restrict_mem hP] with z hz
    dsimp only [TP,actualNormalEndIntrinsicTransposePairing]
    rw [coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 ⟨z,hPoff hz⟩,
      actualIntrinsicTransposePairing_normal S hS z0 side anchor s ⟨z,hPoff hz⟩ (hpoint z hz) u chi f hf F hF]
  have hSeq : (fun z => (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
      SP (coverBaseExtension S.bundle (S.atlas.charts s) q0 z)) =ᵐ[volume.restrict P]
        actualNormalEndIntrinsicSourcePairing S z0 side anchor s u w chi chiTime f F := by
    filter_upwards [ae_restrict_mem hP] with z hz
    dsimp only [SP,actualNormalEndIntrinsicSourcePairing]
    rw [coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 ⟨z,hPoff hz⟩,
      actualIntrinsicSourcePairing_normal S hS z0 side anchor s ⟨z,hPoff hz⟩ (hpoint z hz) u w chi chiTime f F]
  refine ⟨hTnormal.congr hTeq,hSnormal.congr hSeq,?_⟩
  have hTi := actualAtlasNormalSheet_integral S hS s q0 P hP hPoff hinj TP
  have hSi := actualAtlasNormalSheet_integral S hS s q0 P hP hPoff hinj SP
  rw [← himage] at hTi hSi
  exact (integral_congr_ae hTeq).symm.trans
    (hTi.symm.trans (hw.2.2.trans (hSi.trans (integral_congr_ae hSeq))))

#print axioms actualMaximalGraph_normalIntrinsic_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicWeakIntegral
end
