import KnotHolonomy.ContractRevision20261020.NativeEndChartNondegenerate

/-!
Uniform two-sided scalar integration bounds on the actual translated
end charts. Both constants come from the SAME baseline compact metric
patch; the lower bound is derived from its genuine smooth inverse.
No section, translation, or quantitative volume premise enters their
choice.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeEndScalarIntegralBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeRiemannianParameterGram NativeParameterMetricBounds NativeParameterScalarIntegration
open NativeEndReferenceCalculus NativeEndTranslationMeasure NativeEndChartNondegenerate

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance nativeEndIntegralBoundMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeEndIntegralBoundBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem nativeTranslatedEndChart_compact_lintegral_upper
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQe : Q ⊆ e.source) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (S : Set (Model 4)),
      MeasurableSet S → S ⊆ Q → (∀ z ∈ S, 1 < (e z).val.2.val) →
      ∀ (f : ASDGeometry.Complement G → ℝ≥0∞), Measurable f →
      (∫⁻ q in nativeTranslatedEndChart G side c hc anchor e '' S, f q ∂μ) ≤
        B * ∫⁻ z in S, f (nativeTranslatedEndChart G side c hc anchor e z) := by
  let e0 := nativeTranslatedEndChart G side 0 (by rfl) anchor e
  have hQ0 : Q ⊆ e0.source := by simpa only [e0,nativeTranslatedEndChart_source] using hQe
  have hdensity := (actualParameterDensity_continuousOn G D.metric e0 e0.source
    e0.open_source (nativeTranslatedEndChart_contMDiffOn G side 0 (by rfl) anchor e he)).mono hQ0
  obtain ⟨B,hB⟩ := hQ.bddAbove_image hdensity
  refine ⟨ENNReal.ofReal (max 1 B),ENNReal.ofReal_lt_top,?_⟩
  intro c hc S hS hSQ ht f hf
  rw [nativeTranslatedEndChart_lintegral G nu D hD μ hμ side anchor e he c hc S hS
    (hSQ.trans hQe) ht f hf,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with z hz
  apply _root_.mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact (hB (mem_image_of_mem _ (hSQ hz))).trans (le_max_right _ _)

theorem nativeTranslatedEndChart_compact_pullback_lintegral_le
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (hi : ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,Model 4) ∞ e.symm e.target)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQe : Q ⊆ e.source) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (S : Set (Model 4)),
      MeasurableSet S → S ⊆ Q → (∀ z ∈ S, 1 < (e z).val.2.val) →
      ∀ (f : ASDGeometry.Complement G → ℝ≥0∞), Measurable f →
      (∫⁻ z in S, f (nativeTranslatedEndChart G side c hc anchor e z)) ≤
        A * ∫⁻ q in nativeTranslatedEndChart G side c hc anchor e '' S, f q ∂μ := by
  obtain ⟨b,hb,hbound⟩ := nativeTranslatedEndChart_compact_uniform_lintegral_lower
    G nu D hD μ hμ side anchor e he hi Q hQ hQe
  have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
  refine ⟨(ENNReal.ofReal b)⁻¹,(ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hb)),?_⟩
  intro c hc S hS hSQ ht f hf
  have h := _root_.mul_le_mul_right (hbound c hc S hS hSQ ht f hf) (ENNReal.ofReal b)⁻¹
  simpa only [ENNReal.inv_mul_cancel_left hb0 ENNReal.ofReal_ne_top] using h

/-- A single fixed compact end patch supplies both integration constants
for every outward shift, every measurable subpatch, and every scalar
integrand. The exact t > 1 condition is retained. -/
theorem nativeTranslatedEndChart_compact_integral_comparison
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (hi : ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,Model 4) ∞ e.symm e.target)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQe : Q ⊆ e.source) :
    ∃ A B : ℝ≥0∞, A < ⊤ ∧ B < ⊤ ∧
      ∀ (c : ℝ) (hc : 0 ≤ c) (S : Set (Model 4)),
      MeasurableSet S → S ⊆ Q → (∀ z ∈ S, 1 < (e z).val.2.val) →
      ∀ (f : ASDGeometry.Complement G → ℝ≥0∞), Measurable f →
      ((∫⁻ z in S, f (nativeTranslatedEndChart G side c hc anchor e z)) ≤
        A * ∫⁻ q in nativeTranslatedEndChart G side c hc anchor e '' S, f q ∂μ) ∧
      ((∫⁻ q in nativeTranslatedEndChart G side c hc anchor e '' S, f q ∂μ) ≤
        B * ∫⁻ z in S, f (nativeTranslatedEndChart G side c hc anchor e z)) := by
  obtain ⟨A,hA,hpull⟩ := nativeTranslatedEndChart_compact_pullback_lintegral_le
    G nu D hD μ hμ side anchor e he hi Q hQ hQe
  obtain ⟨B,hB,hpush⟩ := nativeTranslatedEndChart_compact_lintegral_upper
    G nu D hD μ hμ side anchor e he Q hQ hQe
  exact ⟨A,B,hA,hB,fun c hc S hS hSQ ht f hf =>
    ⟨hpull c hc S hS hSQ ht f hf,hpush c hc S hS hSQ ht f hf⟩⟩

end KnotHolonomy.ContractRevision20261020.NativeEndScalarIntegralBounds
