import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalIntegration
import KnotHolonomy.ContractRevision20261020.NativePartialChartAEPullback

/-! Pullback of the original almost-everywhere classes to every actual
normal covering sheet. Strict positivity of the original continuous
normal density supplies the required absolute continuity. The final
integral identities therefore apply to the actual weak Sobolev classes,
without assuming that they have a pointwise smooth representative. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeNormalCoverMeasure NativeNormalComplementChart NativeNormalChartVolume
open NativeRiemannianPartialChartMeasure NativeNormalSurfaceDensityBounds
open NativeNormalCoverPhysicalIntegration NativePartialChartAEPullback

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualNormalChart_volume_absolutelyContinuous (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source) :
    volume.restrict S ≪
      (actualPartialChartMeasure G μ (actualNormalComplementChart G (D.normalCharts s) q₀)).restrict S := by
  let e := actualNormalComplementChart G (D.normalCharts s) q₀
  let ρ := fun z => ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z)
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).measurable
  have heq : (actualPartialChartMeasure G μ e).restrict S =
      (volume.restrict S).withDensity ρ := by
    have h := congrArg (fun η : Measure (Model 4) => η.restrict S)
      (actualNormalChartMeasure_density G nu hnu D hD μ hμ q₀ s)
    simpa only [Measure.restrict_restrict_of_subset hsub,restrict_withDensity hS] using h
  rw [heq]
  apply withDensity_absolutelyContinuous' hρ.aemeasurable.restrict
  exact Filter.Eventually.of_forall (fun z =>
    (ENNReal.ofReal_pos.mpr (actualNormalSurfaceDensity_pos nu hnu (D.surfaceMetrics s) z)).ne')

theorem actualNormalChart_ae_comp (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (P : ASDGeometry.Complement G → Prop)
    (hP : ∀ᵐ q ∂μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S), P q) :
    ∀ᵐ y ∂volume.restrict S, P (actualNormalComplementChart G (D.normalCharts s) q₀ y) :=
  (actualNormalChart_volume_absolutelyContinuous G nu hnu D hD μ hμ q₀ s S hS hsub).ae_le
    (actualPartialChart_ae_comp G μ (actualNormalComplementChart G (D.normalCharts s) q₀)
      S hS hsub P hP)

theorem actualNormalChart_aemeasurable_comp (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    {W : Type*} [MeasurableSpace W] (f : ASDGeometry.Complement G → W)
    (hf : AEMeasurable f (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S))) :
    AEMeasurable (fun y => f (actualNormalComplementChart G (D.normalCharts s) q₀ y))
      (volume.restrict S) :=
  (actualPartialChart_aemeasurable_comp G μ (actualNormalComplementChart G (D.normalCharts s) q₀)
    S hS hsub f hf).mono_ac
      (actualNormalChart_volume_absolutelyContinuous G nu hnu D hD μ hμ q₀ s S hS hsub)

theorem actualNormalCover_ae_comp (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (P : ASDGeometry.Complement G → Prop)
    (hP : ∀ᵐ q ∂μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S), P q) :
    ∀ᵐ z ∂volume.restrict (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S),
      P (actualNormalComplementChart G (D.normalCharts s) q₀
        (ASDGeometry.normalUniformizingCoordinates nu z)) := by
  have hy := actualNormalChart_ae_comp G nu hnu D hD μ hμ q₀ s S hS hsub P hP
  have hp := (actualNormalUniformizing_measurePreserving nu hnu).restrict_preimage hS
  apply ae_of_ae_map (p := fun y => P (actualNormalComplementChart G (D.normalCharts s) q₀ y))
    hp.aemeasurable
  rw [hp.map_eq]
  exact hy

theorem actualNormalCover_aemeasurable_comp (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    {W : Type*} [MeasurableSpace W] (f : ASDGeometry.Complement G → W)
    (hf : AEMeasurable f (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S))) :
    AEMeasurable (fun z => f (actualNormalComplementChart G (D.normalCharts s) q₀
      (ASDGeometry.normalUniformizingCoordinates nu z)))
      (volume.restrict (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S)) := by
  have hy := actualNormalChart_aemeasurable_comp G nu hnu D hD μ hμ q₀ s S hS hsub f hf
  have hp := (actualNormalUniformizing_measurePreserving nu hnu).restrict_preimage hS
  have hy' : AEMeasurable (fun y => f (actualNormalComplementChart G (D.normalCharts s) q₀ y))
      ((volume.restrict (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S)).map
        (ASDGeometry.normalUniformizingCoordinates nu)) := by
    rw [hp.map_eq]
    exact hy
  exact hy'.comp_aemeasurable' hp.aemeasurable

/-- The exact density law holds for the original almost-everywhere
physical class, retaining its current pointwise definition. -/
theorem actualNormalCover_lintegral_density_ae (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (f : ASDGeometry.Complement G → ℝ≥0∞)
    (hf : AEMeasurable f (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S))) :
    (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
      ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z) *
        f (actualNormalComplementChart G (D.normalCharts s) q₀
          (ASDGeometry.normalUniformizingCoordinates nu z))) =
      ∫⁻ q in actualNormalComplementChart G (D.normalCharts s) q₀ '' S, f q ∂μ := by
  have hpull := actualNormalCover_ae_comp G nu hnu D hD μ hμ q₀ s S hS hsub
    (fun q => f q = hf.mk f q) hf.ae_eq_mk
  calc
    _ = ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
        ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z) *
          hf.mk f (actualNormalComplementChart G (D.normalCharts s) q₀
            (ASDGeometry.normalUniformizingCoordinates nu z)) := by
      apply lintegral_congr_ae
      filter_upwards [hpull] with z hz
      rw [hz]
    _ = ∫⁻ q in actualNormalComplementChart G (D.normalCharts s) q₀ '' S, hf.mk f q ∂μ :=
      actualNormalCover_lintegral_density G nu hnu D hD μ hμ q₀ s S hS hsub
        (hf.mk f) hf.measurable_mk
    _ = _ := lintegral_congr_ae hf.ae_eq_mk.symm

/-- One compact geometric constant works for all original almost-
everywhere scalar classes, so no measurable representative selection
becomes an additional premise of a later Sobolev estimate. -/
theorem actualNormalCover_compact_lintegral_bound_ae (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (Model 4)), MeasurableSet S → S ⊆ Q →
      S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source →
      ∀ (f : ASDGeometry.Complement G → ℝ≥0∞),
      AEMeasurable f (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S)) →
      ENNReal.ofReal c * (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
        f (actualNormalComplementChart G (D.normalCharts s) q₀
          (ASDGeometry.normalUniformizingCoordinates nu z))) ≤
        ∫⁻ q in actualNormalComplementChart G (D.normalCharts s) q₀ '' S, f q ∂μ := by
  obtain ⟨c,hc,hbound⟩ := actualNormalCover_compact_lintegral_bound
    G nu hnu D hD μ hμ q₀ s Q hQ
  refine ⟨c,hc,?_⟩
  intro S hS hSQ hsource f hf
  have hpull := actualNormalCover_ae_comp G nu hnu D hD μ hμ q₀ s S hS hsource
    (fun q => f q = hf.mk f q) hf.ae_eq_mk
  calc
    _ = ENNReal.ofReal c * (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
        hf.mk f (actualNormalComplementChart G (D.normalCharts s) q₀
          (ASDGeometry.normalUniformizingCoordinates nu z))) :=
      congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal c * t) (lintegral_congr_ae hpull)
    _ ≤ ∫⁻ q in actualNormalComplementChart G (D.normalCharts s) q₀ '' S, hf.mk f q ∂μ :=
      hbound S hS hSQ hsource (hf.mk f) hf.measurable_mk
    _ = _ := lintegral_congr_ae hf.ae_eq_mk.symm

#print axioms actualNormalChart_volume_absolutelyContinuous
#print axioms actualNormalCover_ae_comp
#print axioms actualNormalCover_lintegral_density_ae
#print axioms actualNormalCover_compact_lintegral_bound_ae

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEPullback
