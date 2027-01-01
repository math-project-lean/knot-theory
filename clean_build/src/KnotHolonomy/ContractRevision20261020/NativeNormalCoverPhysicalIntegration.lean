import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMeasure
import KnotHolonomy.ContractRevision20261020.NativePartialChartScalarIntegration
import KnotHolonomy.ContractRevision20261020.NativeNormalSurfaceDensityBounds

/-! Exact scalar integration between the original normal cover and the
original physical Riemannian measure. The full inverse image contains
every covering sheet. Its density and compact comparison constants are
derived from the actual surface metric; no measure-comparison premise
or separately chosen geometric witness is introduced. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalIntegration
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeNormalCoverMeasure NativeNormalComplementChart NativeNormalChartVolume
open NativeRiemannianPartialChartMeasure NativePartialChartScalarIntegration
open NativeNormalSurfaceDensityBounds

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualNormalCover_source_preimage (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) (q₀ : ASDGeometry.Complement G) :
    ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
      (actualNormalComplementChart G C q₀).source = ASDAdjoint.OffAxisSource nu C := by
  rw [actualNormalComplementChart_source]
  rfl

/-- The integration parametrization is pointwise the original physical
coverPoint on its genuine off-axis source. -/
theorem actualNormalCover_chart_point (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) (q₀ : ASDGeometry.Complement G)
    (z : ASDAdjoint.OffAxisSource nu C) :
    actualNormalComplementChart G C q₀ (ASDGeometry.normalUniformizingCoordinates nu z.val) =
      ASDAdjoint.coverPoint nu C z := by
  apply Subtype.ext
  exact actualNormalComplementChart_val G C q₀
    (ASDGeometry.normalUniformizingCoordinates nu z.val)
    (by change z.val ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
          (actualNormalComplementChart G C q₀).source
        rw [actualNormalCover_source_preimage]
        exact z.property)

theorem actualNormalChartMeasure_density (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d) :
    (actualPartialChartMeasure G μ (actualNormalComplementChart G (D.normalCharts s) q₀)).restrict
        (actualNormalComplementChart G (D.normalCharts s) q₀).source =
      (volume.withDensity (fun z => ENNReal.ofReal
        (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z))).restrict
          (actualNormalComplementChart G (D.normalCharts s) q₀).source := by
  let e := actualNormalComplementChart G (D.normalCharts s) q₀
  apply Measure.ext
  intro T hT
  have hI : MeasurableSet (T ∩ e.source) := hT.inter e.open_source.measurableSet
  rw [Measure.restrict_apply hT,Measure.restrict_apply hT,
    actualPartialChartMeasure_apply G μ e (T ∩ e.source) hI inter_subset_right,
    withDensity_apply _ hI]
  exact actualNormalChart_measure_image G nu hnu D hD μ hμ q₀ s
    (T ∩ e.source) hI inter_subset_right

theorem actualNormalChart_lintegral (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (f : ASDGeometry.Complement G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in actualNormalComplementChart G (D.normalCharts s) q₀ '' S, f q ∂μ) =
      ∫⁻ y in S, ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) y) *
        f (actualNormalComplementChart G (D.normalCharts s) q₀ y) := by
  exact actualPartialChart_lintegral_of_density G μ
    (actualNormalComplementChart G (D.normalCharts s) q₀) _
    (ENNReal.measurable_ofReal.comp (actualNormalSurfaceDensity_continuous nu
      (D.surfaceMetrics s)).measurable)
    (actualNormalChartMeasure_density G nu hnu D hD μ hμ q₀ s) S hS hsub f hf

/-- Full normal-cover change of variables with its original smooth
surface density. The actual angular multiplicity is already accounted
for by the proved measure-preserving full covering map. -/
theorem actualNormalCover_lintegral_density (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (f : ASDGeometry.Complement G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
      ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z) *
        f (actualNormalComplementChart G (D.normalCharts s) q₀
          (ASDGeometry.normalUniformizingCoordinates nu z))) =
      ∫⁻ q in actualNormalComplementChart G (D.normalCharts s) q₀ '' S, f q ∂μ := by
  let e := actualNormalComplementChart G (D.normalCharts s) q₀
  let ρ := fun y => ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) y)
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).measurable
  have hfe : AEMeasurable (fun y => f (e y)) (volume.restrict S) :=
    hf.comp_aemeasurable ((e.continuousOn_toFun.mono hsub).aemeasurable hS)
  have h := actualNormalUniformizing_lintegral_preimage_ae nu hnu S hS
    (fun y => ρ y * f (e y)) (hρ.aemeasurable.restrict.mul hfe)
  simp only [ρ,actualNormalSurfaceDensity_uniformizing] at h
  exact h.trans (actualNormalChart_lintegral G nu hnu D hD μ hμ q₀ s S hS hsub f hf).symm

/-- One positive compact constant controls the upstairs integral of
every nonnegative measurable physical scalar, on every measurable
portion of the same compact normal-coordinate set. This directly
applies to squared norms and fourth powers used by the Sobolev proof. -/
theorem actualNormalCover_compact_lintegral_bound (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (Model 4)), MeasurableSet S → S ⊆ Q →
      S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source →
      ∀ (f : ASDGeometry.Complement G → ℝ≥0∞), Measurable f →
      ENNReal.ofReal c * (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
        f (actualNormalComplementChart G (D.normalCharts s) q₀
          (ASDGeometry.normalUniformizingCoordinates nu z))) ≤
        ∫⁻ q in actualNormalComplementChart G (D.normalCharts s) q₀ '' S, f q ∂μ := by
  obtain ⟨c,hc,hbound⟩ := actualNormalSurfaceDensity_compact_lower_bound nu hnu
    (D.surfaceMetrics s) Q hQ
  refine ⟨c,hc,?_⟩
  intro S hS hSQ hsource f hf
  rw [← actualNormalCover_lintegral_density G nu hnu D hD μ hμ q₀ s S hS hsource f hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hpre : MeasurableSet (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S) :=
    hS.preimage (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hpre] with z hz
  apply _root_.mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have h := hbound (ASDGeometry.normalUniformizingCoordinates nu z) (hSQ hz)
  simpa only [actualNormalSurfaceDensity_uniformizing] using h

#print axioms actualNormalCover_chart_point
#print axioms actualNormalCover_lintegral_density
#print axioms actualNormalCover_compact_lintegral_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalIntegration
