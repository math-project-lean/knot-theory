import KnotHolonomy.ContractRevision20261020.NativeTranslatedPhysicalChart
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalIntegration

/-!
Uniform original volume comparison on translated normal patches. The
chart is translated on the actual complement; the full normal covering
map is the original radius-preserving map with its proved multiplicity.
The SAME unshifted surface density is used for every translation, even
when compact sets meet the normal axis in their closure.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedNormalMeasure
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeTranslatedPhysicalChart
open NativeNormalComplementChart NativeNormalChartVolume NativeNormalSurfaceDensityBounds
open NativeNormalCoverMeasure NativeNormalCoverPhysicalIntegration
open NativeRiemannianParameterGram NativeConeVolumeDeterminant

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance nativeTranslatedNormalMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeTranslatedNormalBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

def nativeTranslatedNormalChart (D : ASDGeometry.MetricData G) (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d) :
    OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G) :=
  nativeTranslatedPhysicalChart G side anchor c hc (actualNormalComplementChart G (D.normalCharts s) q₀)

/-- Exact scalar density for the actual translated normal chart. -/
theorem nativeTranslatedNormalChart_lintegral
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (A : Set (Model 4)) (hA : MeasurableSet A)
    (hsource : A ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (hend : ∀ z ∈ A, (actualNormalComplementChart G (D.normalCharts s) q₀ z).val ∈
      actualEndOpen G side)
    (ht : ∀ z ∈ A, 1 < actualAttachedTime d
      (actualNormalComplementChart G (D.normalCharts s) q₀ z).val)
    (f : ASDGeometry.Complement G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in nativeTranslatedNormalChart G D side anchor c hc q₀ s '' A, f q ∂μ) =
      ∫⁻ z in A, ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z) *
        f (nativeTranslatedNormalChart G D side anchor c hc q₀ s z) := by
  unfold nativeTranslatedNormalChart
  rw [nativeTranslatedPhysicalChart_lintegral G nu D hD μ hμ side anchor c hc
    (actualNormalComplementChart G (D.normalCharts s) q₀)
    (actualNormalComplementChart_contMDiffOn G (D.normalCharts s) q₀) A hA hsource hend ht f hf]
  apply setLIntegral_congr_fun hA
  intro z hz
  dsimp only
  rw [actualNormalComplementChart_gram G nu D hD.2.1 q₀ s z (hsource hz),
    actualConeGram_sqrt_det nu hD.1 (D.surfaceMetrics s) (D.normalConnections s) z
      ((mem_actualNormalComplementChart_source G (D.normalCharts s) q₀ z).mp (hsource hz)).2]
  rfl

/-- All original covering sheets, with their exact physical image and
one density independent of the outward translation. -/
theorem nativeTranslatedNormalCover_lintegral_density
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (A : Set (Model 4)) (hA : MeasurableSet A)
    (hsource : A ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (hend : ∀ z ∈ A, (actualNormalComplementChart G (D.normalCharts s) q₀ z).val ∈
      actualEndOpen G side)
    (ht : ∀ z ∈ A, 1 < actualAttachedTime d
      (actualNormalComplementChart G (D.normalCharts s) q₀ z).val)
    (f : ASDGeometry.Complement G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A,
      ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z) *
        f (nativeTranslatedNormalChart G D side anchor c hc q₀ s
          (ASDGeometry.normalUniformizingCoordinates nu z))) =
      ∫⁻ q in nativeTranslatedNormalChart G D side anchor c hc q₀ s '' A, f q ∂μ := by
  let e := nativeTranslatedNormalChart G D side anchor c hc q₀ s
  let ρ := fun z => ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z)
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).measurable
  have hAe : A ⊆ e.source := by
    intro z hz
    exact (nativeTranslatedPhysicalChart_source_iff G side anchor c hc
      (actualNormalComplementChart G (D.normalCharts s) q₀) z).mpr ⟨hsource hz,hend z hz⟩
  have hfe : AEMeasurable (fun z => f (e z)) (volume.restrict A) :=
    hf.comp_aemeasurable ((e.continuousOn_toFun.mono hAe).aemeasurable hA)
  have h := actualNormalUniformizing_lintegral_preimage_ae nu hD.1 A hA
    (fun z => ρ z * f (e z)) (hρ.aemeasurable.restrict.mul hfe)
  simp only [ρ,actualNormalSurfaceDensity_uniformizing] at h
  exact h.trans (nativeTranslatedNormalChart_lintegral G nu D hD μ hμ side anchor c hc
    q₀ s A hA hsource hend ht f hf).symm

/-- One finite pair of geometric constants precedes all translations,
all subpatches, and every scalar integrand. The compact base set may
meet the original normal axis; only its actual physical part is integrated. -/
theorem nativeTranslatedNormalCover_compact_integral_comparison
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ L U : ℝ≥0∞, L < ⊤ ∧ U < ⊤ ∧
      ∀ (c : ℝ) (hc : 0 ≤ c) (A : Set (Model 4)), MeasurableSet A → A ⊆ Q →
      A ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source →
      (∀ z ∈ A, (actualNormalComplementChart G (D.normalCharts s) q₀ z).val ∈ actualEndOpen G side) →
      (∀ z ∈ A, 1 < actualAttachedTime d (actualNormalComplementChart G (D.normalCharts s) q₀ z).val) →
      ∀ (f : ASDGeometry.Complement G → ℝ≥0∞), Measurable f →
      ((∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A,
        f (nativeTranslatedNormalChart G D side anchor c hc q₀ s
          (ASDGeometry.normalUniformizingCoordinates nu z))) ≤
        L * ∫⁻ q in nativeTranslatedNormalChart G D side anchor c hc q₀ s '' A, f q ∂μ) ∧
      ((∫⁻ q in nativeTranslatedNormalChart G D side anchor c hc q₀ s '' A, f q ∂μ) ≤
        U * ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A,
          f (nativeTranslatedNormalChart G D side anchor c hc q₀ s
            (ASDGeometry.normalUniformizingCoordinates nu z))) := by
  obtain ⟨b,hb,hbQ⟩ := actualNormalSurfaceDensity_compact_lower_bound nu hD.1
    (D.surfaceMetrics s) Q hQ
  obtain ⟨B,hBQ⟩ := hQ.bddAbove_image
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).continuousOn
  have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
  refine ⟨(ENNReal.ofReal b)⁻¹,ENNReal.ofReal (max 1 B),
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hb),ENNReal.ofReal_lt_top,?_⟩
  intro c hc A hA hAQ hsource hend ht f hf
  have hpre : MeasurableSet (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A) :=
    hA.preimage (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable
  have hlo : ENNReal.ofReal b *
      (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A,
        f (nativeTranslatedNormalChart G D side anchor c hc q₀ s
          (ASDGeometry.normalUniformizingCoordinates nu z))) ≤
      ∫⁻ q in nativeTranslatedNormalChart G D side anchor c hc q₀ s '' A, f q ∂μ := by
    rw [← nativeTranslatedNormalCover_lintegral_density G nu D hD μ hμ side anchor c hc
      q₀ s A hA hsource hend ht f hf,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hpre] with z hz
    apply _root_.mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    simpa only [actualNormalSurfaceDensity_uniformizing] using
      hbQ (ASDGeometry.normalUniformizingCoordinates nu z) (hAQ hz)
  constructor
  · have h := _root_.mul_le_mul_right hlo (ENNReal.ofReal b)⁻¹
    simpa only [ENNReal.inv_mul_cancel_left hb0 ENNReal.ofReal_ne_top] using h
  · rw [← nativeTranslatedNormalCover_lintegral_density G nu D hD μ hμ side anchor c hc
      q₀ s A hA hsource hend ht f hf,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hpre] with z hz
    apply _root_.mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have h := (hBQ (mem_image_of_mem _ (hAQ hz))).trans (le_max_right 1 B)
    simpa only [actualNormalSurfaceDensity_uniformizing] using h

end KnotHolonomy.ContractRevision20261020.NativeTranslatedNormalMeasure
