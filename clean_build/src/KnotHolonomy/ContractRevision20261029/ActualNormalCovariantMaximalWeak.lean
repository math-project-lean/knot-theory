import KnotHolonomy.ContractRevision20261029.ActualNormalFullSourcePairing
import KnotHolonomy.ContractRevision20261029.ActualNormalVolumeMaximalWeak

/-! The original maximal graph gives an explicit normal-volume weak
identity for every smooth compact one-form test on its geometrically
chosen sheet. Both integrands are proved absolutely L1. The same rough
normal pullback, full source, literal density nu*rho, and original
reference/Levi-Civita covariant test derivative remain in the formula.
The target-dual conversion to the fixed normal Coulomb rows is still a
subsequent obligation; no rough H1 is asserted by this theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCovariantMaximalWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeProductEndSmoothOneForm NativeEndTranslation
open NativeEndParameterGeometry NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor
open NativeOrbifoldBaseDifferential NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualSupportedEndSuspension ActualPhysicalMaximalWeakPairing ActualPhysicalTransposeJetMatrix
open ActualNormalPhysicalTestJets ActualNormalTransposeCovariantPairing ActualNormalFullSourcePairing
open ActualNormalVolumeMaximalWeak

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (z₀ : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

def actualNormalEndFrameExtension (z : Model 4) (i : Fin 4) : Model 4 := by
  classical
  exact if hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart then
    actualNormalEndFrameVector S hS s z₀ side anchor ⟨z,hz⟩ i else 0

def actualNormalCovariantTransposeIntegrand
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (z : Model 4) : ℝ :=
  let L := actualNormalEndFrameExtension S hS s z₀ side anchor z
  let alpha := actualSignedBoundarySuspension S (if side then 1 else -1) z₀ side anchor u chi
  (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    (-(∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
      actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
        inner ℝ (nativeNormalTensorPullback S s alpha z (fun _ : Fin 1 => L i))
          (actualReferenceCoverCovariantTensor S hS s T z ![L d,L r])))

def actualNormalFullSourceIntegrand
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : Model 4) : ℝ :=
  let L := actualNormalEndFrameExtension S hS s z₀ side anchor z
  (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    (∑ i : Fin 4, inner ℝ
      (nativeNormalTensorPullback S s (actualPhysicalFullSourceEncoding S z₀ side anchor u w chi chiTime)
        z (fun _ : Fin 1 => L i)) (T z (fun _ : Fin 1 => L i)))

theorem exists_actualNormalCovariantMaximalWeak
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ z.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
          (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
          (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z₀
            (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
          tsupport chi ⊆ Ioi (1 : ℝ) →
          IntegrableOn (actualNormalCovariantTransposeIntegrand S hS s z₀ side anchor T u chi) (tsupport T) ∧
          IntegrableOn (actualNormalFullSourceIntegrand S hS s z₀ side anchor T u w chi chiTime) (tsupport T) ∧
          (∫ y in tsupport T, actualNormalCovariantTransposeIntegrand S hS s z₀ side anchor T u chi y) =
            ∫ y in tsupport T, actualNormalFullSourceIntegrand S hS s z₀ side anchor T u w chi chiTime y := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  obtain ⟨U,hU,hzU,hUoff,hinj,hreal⟩ :=
    exists_actualNormalVolumeMaximalWeak S hS s side z hztail z₀ anchor
  refine ⟨U,hU,hzU,hUoff,?_⟩
  intro T hT hTc hTs
  obtain ⟨a,ha,C,hC,hCend,hsupp,hCtail,himage,hjets,hweak⟩ := hreal T hT hTc hTs
  intro u w chi chiTime hchi hchiTime hcchi huw hs
  obtain ⟨hF,hG,heq⟩ := hweak u w chi chiTime hchi hchiTime hcchi huw hs
  let q₀ := coverPoint nu (S.atlas.charts s).chart z
  have hyTail (y : Model 4) (hy : y ∈ tsupport T) :
      coverPoint nu (S.atlas.charts s).chart ⟨y,hUoff (hTs hy)⟩ ∈ actualPhysicalTailSet S side := by
    have hc : coverBaseExtension S.bundle (S.atlas.charts s) q₀ y ∈ C := by
      rw [himage]
      exact ⟨y,hy,rfl⟩
    have ht := hCtail hc
    rwa [coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ ⟨y,hUoff (hTs hy)⟩] at ht
  have hFpoint (y : Model 4) (hy : y ∈ tsupport T) :
      actualNormalSheetPairing S s q₀
        (actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi) y =
      actualNormalCovariantTransposeIntegrand S hS s z₀ side anchor T u chi y := by
    let yy : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y,hUoff (hTs hy)⟩
    have hjet : actualReferenceCoverCovariantTensor S hS s (nativeNormalTensorPullback S s a) y =
        actualReferenceCoverCovariantTensor S hS s T y := by
      apply actualReferenceCoverCovariantTensor_congr_germ
      filter_upwards [hU.mem_nhds (hTs hy)] with t ht
      exact (hjets ⟨t,hUoff ht⟩ ht).1
    unfold actualNormalSheetPairing actualNormalCovariantTransposeIntegrand
    rw [coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ yy,
      actualPhysicalTransposePairing_normalCovariant S hS s z₀ side anchor a ha C hC hCend hsupp
        u chi yy (hyTail y hy),hjet]
    simp only [actualNormalEndFrameExtension,dif_pos (hUoff (hTs hy))]
    rfl
  have hGpoint (y : Model 4) (hy : y ∈ tsupport T) :
      actualNormalSheetPairing S s q₀
        (actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime) y =
      actualNormalFullSourceIntegrand S hS s z₀ side anchor T u w chi chiTime y := by
    let yy : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y,hUoff (hTs hy)⟩
    unfold actualNormalSheetPairing actualNormalFullSourceIntegrand
    rw [coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ yy,
      actualPhysicalSourcePairing_normal S hS z₀ side anchor s a u w chi chiTime yy (hyTail y hy),
      (hjets yy (hTs hy)).1]
    simp only [actualNormalEndFrameExtension,dif_pos (hUoff (hTs hy))]
    rfl
  have hFae : (actualNormalSheetPairing S s q₀
      (actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi)) =ᵐ[
      volume.restrict (tsupport T)] actualNormalCovariantTransposeIntegrand S hS s z₀ side anchor T u chi := by
    filter_upwards [ae_restrict_mem (isClosed_tsupport T).measurableSet] with y hy
    exact hFpoint y hy
  have hGae : (actualNormalSheetPairing S s q₀
      (actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime)) =ᵐ[
      volume.restrict (tsupport T)] actualNormalFullSourceIntegrand S hS s z₀ side anchor T u w chi chiTime := by
    filter_upwards [ae_restrict_mem (isClosed_tsupport T).measurableSet] with y hy
    exact hGpoint y hy
  exact ⟨hF.congr hFae,hG.congr hGae,
    (integral_congr_ae hFae).symm.trans (heq.trans (integral_congr_ae hGae))⟩

#print axioms exists_actualNormalCovariantMaximalWeak
end KnotHolonomy.ContractRevision20261029.ActualNormalCovariantMaximalWeak
end
