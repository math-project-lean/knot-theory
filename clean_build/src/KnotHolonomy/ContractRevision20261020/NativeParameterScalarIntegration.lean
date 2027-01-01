import KnotHolonomy.ContractRevision20261020.NativeParameterMetricBounds
import KnotHolonomy.ContractRevision20261020.NativePartialChartScalarIntegration

/-!
The original Riemannian measure in an arbitrary genuine smooth parameter
chart. The density is measurably extended only from the actual source;
arbitrary chart totalizations outside that source are not used. For every
actual translated end chart the scalar integral uses one fixed baseline
metric density, so its comparison constants do not depend on the slab.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeParameterScalarIntegration
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeRiemannianParameterGram NativeRiemannianPartialChartMeasure
open NativePartialChartScalarIntegration NativeParameterMetricBounds
open NativeEndReferenceCalculus NativeEndTranslationMeasure
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance nativeParameterScalarMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeParameterScalarBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

def actualParameterDensityExtension (g : ASDGeometry.Metric G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)) : Model 4 → ℝ≥0∞ := by
  classical
  exact e.source.piecewise
    (fun z => ENNReal.ofReal (Real.sqrt (actualParameterGram G g e z).det)) (fun _ => 0)

theorem actualParameterDensityExtension_on_source (g : ASDGeometry.Metric G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (z : Model 4) (hz : z ∈ e.source) :
    actualParameterDensityExtension G g e z =
      ENNReal.ofReal (Real.sqrt (actualParameterGram G g e z).det) := by
  classical
  simp only [actualParameterDensityExtension,piecewise_eq_of_mem e.source _ _ hz]

theorem actualParameterDensityExtension_measurable (g : ASDGeometry.Metric G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source) :
    Measurable (actualParameterDensityExtension G g e) := by
  classical
  exact (ENNReal.continuous_ofReal.comp_continuousOn
    (actualParameterDensity_continuousOn G g e e.source e.open_source he)).measurable_piecewise
      continuousOn_const e.open_source.measurableSet

/-- The exact inverse chart measure equals the density of the SAME
physical metric on its actual source. -/
theorem actualParameterChartMeasure_density (g : ASDGeometry.Metric G)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source) :
    (actualPartialChartMeasure G μ e).restrict e.source =
      (volume.withDensity (actualParameterDensityExtension G g e)).restrict e.source := by
  apply Measure.ext
  intro S hS
  have hI : MeasurableSet (S ∩ e.source) := hS.inter e.open_source.measurableSet
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS,
    actualPartialChartMeasure_apply G μ e (S ∩ e.source) hI inter_subset_right,
    withDensity_apply _ hI,actualPartialChart_measure_image G g μ hμ e he
      (S ∩ e.source) hI inter_subset_right]
  apply setLIntegral_congr_fun hI
  intro z hz
  exact (actualParameterDensityExtension_on_source G g e z hz.2).symm

/-- Full scalar change of variables, with the genuine parameter Gram
density and without measurability assumptions on chart totalizations. -/
theorem actualParameterChart_lintegral (g : ASDGeometry.Metric G)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source)
    (S : Set (Model 4)) (hS : MeasurableSet S) (hSe : S ⊆ e.source)
    (f : ASDGeometry.Complement G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in e '' S, f q ∂μ) = ∫⁻ z in S,
      ENNReal.ofReal (Real.sqrt (actualParameterGram G g e z).det) * f (e z) := by
  rw [actualPartialChart_lintegral_of_density G μ e
    (actualParameterDensityExtension G g e)
    (actualParameterDensityExtension_measurable G g e he)
    (actualParameterChartMeasure_density G g μ hμ e he) S hS hSe f hf]
  apply setLIntegral_congr_fun hS
  intro z hz
  dsimp only
  rw [actualParameterDensityExtension_on_source G g e z (hSe hz)]

/-- Every actual translated end scalar integral uses exactly the same
baseline density on the unchanged t > 1 parameter domain. -/
theorem nativeTranslatedEndChart_lintegral
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (c : ℝ) (hc : 0 ≤ c) (S : Set (Model 4)) (hS : MeasurableSet S) (hSe : S ⊆ e.source)
    (ht : ∀ z ∈ S, 1 < (e z).val.2.val)
    (f : ASDGeometry.Complement G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in nativeTranslatedEndChart G side c hc anchor e '' S, f q ∂μ) =
      ∫⁻ z in S, ENNReal.ofReal (Real.sqrt
        (actualParameterGram G D.metric (nativeTranslatedEndChart G side 0 (by rfl) anchor e) z).det) *
          f (nativeTranslatedEndChart G side c hc anchor e z) := by
  rw [actualParameterChart_lintegral G D.metric μ hμ
    (nativeTranslatedEndChart G side c hc anchor e)
    (nativeTranslatedEndChart_contMDiffOn G side c hc anchor e he) S hS
    (by simpa only [nativeTranslatedEndChart_source] using hSe) f hf]
  apply setLIntegral_congr_fun hS
  intro z hz
  dsimp only
  rw [nativeTranslatedEndChart_gram_eq G nu D hD side c 0 hc (by rfl) anchor e he z
    (hSe hz) (ht z hz)]

/-- One baseline lower density constant controls every translated
pullback integral over the same genuine compact parameter patch. -/
theorem nativeTranslatedEndChart_lintegral_lower
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQe : Q ⊆ e.source)
    (hQdiff : ∀ z ∈ Q, Function.Injective (actualParameterTangent G
      (nativeTranslatedEndChart G side 0 (by rfl) anchor e) z)) :
    ∃ b : ℝ, 0 < b ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (S : Set (Model 4)),
      MeasurableSet S → S ⊆ Q → (∀ z ∈ S, 1 < (e z).val.2.val) →
      ∀ f : ASDGeometry.Complement G → ℝ≥0∞, Measurable f →
      ENNReal.ofReal b * (∫⁻ z in S, f (nativeTranslatedEndChart G side c hc anchor e z)) ≤
        ∫⁻ q in nativeTranslatedEndChart G side c hc anchor e '' S, f q ∂μ := by
  let e0 := nativeTranslatedEndChart G side 0 (by rfl) anchor e
  have hQ0 : Q ⊆ e0.source := by simpa only [e0,nativeTranslatedEndChart_source] using hQe
  obtain ⟨b,hb,hbound⟩ := actualParameterDensity_compact_lower_bound G D.metric e0 e0.source
    e0.open_source (nativeTranslatedEndChart_contMDiffOn G side 0 (by rfl) anchor e he)
    Q hQ hQ0 hQdiff
  refine ⟨b,hb,?_⟩
  intro c hc S hS hSQ ht f hf
  rw [nativeTranslatedEndChart_lintegral G nu D hD μ hμ side anchor e he c hc S hS
    (hSQ.trans hQe) ht f hf,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with z hz
  exact _root_.mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbound z (hSQ hz))) _

end KnotHolonomy.ContractRevision20261020.NativeParameterScalarIntegration
