import KnotHolonomy.ContractRevision20261029.ActualNormalChartLocalizedMeasure
import KnotHolonomy.ContractRevision20261020.NativeFourDimensionalNormalJacobian
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalIntegration
import KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateLocalInverse

/-! Exact scalar integration on one genuine injective sheet of the
original normal cover. The original degree nu and original surface metric
density are retained. Both integral and integrability statements hold for
the same physical function, without assuming its measurability separately.
These are the measure identities needed by the actual compact normal tests.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualNormalSheetIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeNormalComplementChart NativeNormalChartVolume NativeNormalSurfaceDensityBounds
open NativeNormalCoverPhysicalIntegration NativeFourDimensionalNormalJacobian
open NativeNormalCoverMetricCoordinates NativeOriginalConeCoverMetric
open NativeCoverCoordinateDifferential NativeOrbifoldBaseDifferential
open ActualNormalChartLocalizedMeasure ActualNormalCoordinateLocalInverse

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

variable (nu : ℕ) (hnu : 0 < nu) (D : ASDGeometry.MetricData G)
  (hD : ASDGeometry.ConeNormalForm G nu D)
  (mu : ASDGeometry.VolumeMeasure G) (hmu : ASDGeometry.MetricVolumeCondition G D.metric mu)
  (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
  (U : Set (Model 4)) (hU : MeasurableSet U)
  (hoff : U ⊆ OffAxisSource (G := G) nu (D.normalCharts s))
  (hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) U)

include hoff in
private theorem sheet_image_source :
    ASDGeometry.normalUniformizingCoordinates nu '' U ⊆
      (actualNormalComplementChart G (D.normalCharts s) q₀).source := by
  rintro y ⟨z,hz,rfl⟩
  have hh := hoff hz
  rw [← actualNormalCover_source_preimage G nu (D.normalCharts s) q₀] at hh
  exact hh

include hU hinj in
private theorem sheet_image_measurable :
    MeasurableSet (ASDGeometry.normalUniformizingCoordinates nu '' U) :=
  hU.image_of_continuousOn_injOn
    (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousOn hinj

include hnu hD hmu hU hoff hinj in
/-- The actual physical integral equals the one-sheet normal integral,
with its exact degree and original density. No measure is substituted. -/
theorem actualNormalSheet_integral (f : ASDGeometry.Complement G → ℝ) :
    let e := actualNormalComplementChart G (D.normalCharts s) q₀
    (∫ q in e '' (ASDGeometry.normalUniformizingCoordinates nu '' U), f q ∂mu) =
      ∫ z in U, (nu : ℝ) * actualNormalSurfaceDensity nu (D.surfaceMetrics s) z *
        f (e (ASDGeometry.normalUniformizingCoordinates nu z)) := by
  dsimp only
  let e := actualNormalComplementChart G (D.normalCharts s) q₀
  let A := ASDGeometry.normalUniformizingCoordinates nu '' U
  have hA : MeasurableSet A := sheet_image_measurable nu U hU hinj
  have hAs : A ⊆ e.source := sheet_image_source G nu D q₀ s U hoff
  have himage : MeasurableSet (e '' A) := chart_image_measurable G e A hA hAs
  have hn (z : Model 4) (hz : z ∈ U) : ASDGeometry.normalProjection z ≠ 0 :=
    actualOffAxisCover_normalProjection_ne_zero G nu (D.normalCharts s) ⟨z,hoff hz⟩
  calc
    (∫ q in e '' A, f q ∂mu) = ∫ q in e '' A, f (e (e.symm q)) ∂mu := by
      apply setIntegral_congr_fun himage
      rintro q ⟨y,hy,rfl⟩
      change f (e y) = f (e (e.symm (e y)))
      rw [e.left_inv (hAs hy)]
    _ = ∫ y in A, actualNormalSurfaceDensity nu (D.surfaceMetrics s) y * f (e y) :=
      actualNormalChart_integral_on_subset G nu hnu D hD mu hmu q₀ s A hA hAs (fun y => f (e y))
    _ = _ := by
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU
        (fun z hz => (actualNormalUniformizing_hasFDerivAt nu z (hn z hz)).hasFDerivWithinAt)
        hinj]
      apply setIntegral_congr_fun hU
      intro z hz
      change |(actualNormalUniformizingDifferential nu z).det| •
        (actualNormalSurfaceDensity nu (D.surfaceMetrics s)
          (ASDGeometry.normalUniformizingCoordinates nu z) *
            f (e (ASDGeometry.normalUniformizingCoordinates nu z))) = _
      rw [← actualNormalUniformizing_fderiv nu z (hn z hz),
        actualNormalUniformizing_abs_det_fderiv nu hnu z (hn z hz),
        actualNormalSurfaceDensity_uniformizing, smul_eq_mul]
      exact (mul_assoc _ _ _).symm

include hnu hD hmu hU hoff hinj in
/-- Two-way integrability for the same physical one-sheet pairing. -/
theorem actualNormalSheet_integrable_iff (f : ASDGeometry.Complement G → ℝ) :
    let e := actualNormalComplementChart G (D.normalCharts s) q₀
    IntegrableOn f (e '' (ASDGeometry.normalUniformizingCoordinates nu '' U)) mu ↔
      IntegrableOn (fun z => (nu : ℝ) * actualNormalSurfaceDensity nu (D.surfaceMetrics s) z *
        f (e (ASDGeometry.normalUniformizingCoordinates nu z))) U := by
  dsimp only
  let e := actualNormalComplementChart G (D.normalCharts s) q₀
  let A := ASDGeometry.normalUniformizingCoordinates nu '' U
  have hA : MeasurableSet A := sheet_image_measurable nu U hU hinj
  have hAs : A ⊆ e.source := sheet_image_source G nu D q₀ s U hoff
  have himage : MeasurableSet (e '' A) := chart_image_measurable G e A hA hAs
  have hn (z : Model 4) (hz : z ∈ U) : ASDGeometry.normalProjection z ≠ 0 :=
    actualOffAxisCover_normalProjection_ne_zero G nu (D.normalCharts s) ⟨z,hoff hz⟩
  have heq : f =ᵐ[mu.restrict (e '' A)] (fun q => f (e (e.symm q))) := by
    filter_upwards [ae_restrict_mem himage] with q hq
    obtain ⟨y,hy,rfl⟩ := hq
    rw [e.left_inv (hAs hy)]
  calc
    IntegrableOn f (e '' A) mu ↔ IntegrableOn (fun q => f (e (e.symm q))) (e '' A) mu :=
      integrable_congr heq
    _ ↔ IntegrableOn (fun y => actualNormalSurfaceDensity nu (D.surfaceMetrics s) y * f (e y)) A :=
      actualNormalChart_integrable_on_subset_iff G nu hnu D hD mu hmu q₀ s A hA hAs (fun y => f (e y))
    _ ↔ _ := by
      rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU
        (fun z hz => (actualNormalUniformizing_hasFDerivAt nu z (hn z hz)).hasFDerivWithinAt)
        hinj]
      apply integrable_congr
      filter_upwards [ae_restrict_mem hU] with z hz
      change |(actualNormalUniformizingDifferential nu z).det| •
        (actualNormalSurfaceDensity nu (D.surfaceMetrics s)
          (ASDGeometry.normalUniformizingCoordinates nu z) *
            f (e (ASDGeometry.normalUniformizingCoordinates nu z))) = _
      rw [← actualNormalUniformizing_fderiv nu z (hn z hz),
        actualNormalUniformizing_abs_det_fderiv nu hnu z (hn z hz),
        actualNormalSurfaceDensity_uniformizing, smul_eq_mul, mul_assoc]

#print axioms actualNormalSheet_integral
#print axioms actualNormalSheet_integrable_iff
end KnotHolonomy.ContractRevision20261029.ActualNormalSheetIntegral

namespace KnotHolonomy.ContractRevision20261029.ActualNormalSheetIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeNormalComplementChart NativeNormalChartVolume NativeNormalSurfaceDensityBounds
open NativeNormalCoverPhysicalIntegration NativeOrbifoldBaseDifferential NativeCoverCoordinateDifferential
open ActualNormalCoordinateLocalInverse

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualNormalSheetPoint_eq (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀
      (ASDGeometry.normalUniformizingCoordinates nu z.val) =
        coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val := by
  rw [← hS.atlasReduction.1 s]
  exact (actualNormalCover_chart_point S.completion nu (S.atlas.charts s).chart q₀ z).trans
    (coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z).symm

include hS in
theorem actualNormalSheetPoint_image (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (hoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀ ''
      (ASDGeometry.normalUniformizingCoordinates nu '' U) =
        coverBaseExtension S.bundle (S.atlas.charts s) q₀ '' U := by
  rw [image_image]
  apply image_congr
  intro z hz
  exact actualNormalSheetPoint_eq S hS s q₀ ⟨z,hoff hz⟩

include hS in
/-- Exact original physical map and measure, for every original atlas
sheet on which the retained normal map is injective. -/
theorem actualAtlasNormalSheet_integral (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion) (U : Set (Model 4)) (hU : MeasurableSet U)
    (hoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) U)
    (f : ASDGeometry.Complement S.completion → ℝ) :
    (∫ q in coverBaseExtension S.bundle (S.atlas.charts s) q₀ '' U, f q ∂S.measure) =
      ∫ z in U, (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
        f (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z) := by
  have ho : U ⊆ OffAxisSource (G := S.completion) nu (S.metricData.normalCharts s) := by
    simpa only [hS.atlasReduction.1 s] using hoff
  have h := actualNormalSheet_integral S.completion nu hS.metric.1 S.metricData hS.metric.2.1
    S.measure hS.volume q₀ s U hU ho hinj f
  dsimp only at h
  rw [actualNormalSheetPoint_image S hS s q₀ U hoff] at h
  refine h.trans (setIntegral_congr_fun hU ?_)
  intro z hz
  dsimp only
  rw [actualNormalSheetPoint_eq S hS s q₀ ⟨z,hoff hz⟩]

include hS in
theorem actualAtlasNormalSheet_integrable_iff (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion) (U : Set (Model 4)) (hU : MeasurableSet U)
    (hoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) U)
    (f : ASDGeometry.Complement S.completion → ℝ) :
    IntegrableOn f (coverBaseExtension S.bundle (S.atlas.charts s) q₀ '' U) S.measure ↔
      IntegrableOn (fun z => (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
        f (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z)) U := by
  have ho : U ⊆ OffAxisSource (G := S.completion) nu (S.metricData.normalCharts s) := by
    simpa only [hS.atlasReduction.1 s] using hoff
  have h := actualNormalSheet_integrable_iff S.completion nu hS.metric.1 S.metricData hS.metric.2.1
    S.measure hS.volume q₀ s U hU ho hinj f
  dsimp only at h
  rw [actualNormalSheetPoint_image S hS s q₀ U hoff] at h
  refine h.trans (integrable_congr ?_)
  filter_upwards [ae_restrict_mem hU] with z hz
  rw [actualNormalSheetPoint_eq S hS s q₀ ⟨z,hoff hz⟩]

include hS in
/-- Injectivity of the actual normal sheet is inherited from the
constructed original cover-coordinate diffeomorphism. -/
theorem actualNormalUniformizing_injOn_of_coverCoordinates (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (hoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hinj : InjOn (coverCoordinates S.bundle (S.atlas.charts s) q₀) U) :
    InjOn (ASDGeometry.normalUniformizingCoordinates nu) U := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro z hz w hw heq
  apply hinj hz hw
  have hp : coverBaseExtension S.bundle (S.atlas.charts s) q₀ z =
      coverBaseExtension S.bundle (S.atlas.charts s) q₀ w := by
    rw [← actualNormalSheetPoint_eq S hS s q₀ ⟨z,hoff hz⟩,
      ← actualNormalSheetPoint_eq S hS s q₀ ⟨w,hoff hw⟩,heq]
  exact congrArg (extChartAt (𝓡 4) q₀) hp

#print axioms actualAtlasNormalSheet_integral
#print axioms actualAtlasNormalSheet_integrable_iff
#print axioms actualNormalUniformizing_injOn_of_coverCoordinates
end KnotHolonomy.ContractRevision20261029.ActualNormalSheetIntegral
end
