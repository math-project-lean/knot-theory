import KnotHolonomy.ContractRevision20261020.NativeTranslatedNormalMeasure
import KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverGradient

/-! The compact support of one baseline full-cover cutoff determines
one actual physical normal patch. Its translated volume comparison is
uniform in the shift. All cover points and their image sets are the
original ones, with every covering sheet counted by the proved measure
formula; the normal axis contributes zero volume. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverPatch
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeTranslatedNormalMeasure
open NativeTranslatedPhysicalChart NativeEndPhysicalInverse NativeTranslatedCoverGradient
open NativeNormalComplementChart NativeNormalCoverPhysicalIntegration NativeNormalCoverAlmostEverywhere

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeTranslatedPatchMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeTranslatedPatchBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def nativeTranslatedCoverPatchSource (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (Q : Set (Model 4)) : Set (Model 4) :=
  (ASDGeometry.normalUniformizingCoordinates nu '' Q) ∩
    (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀).source

theorem nativeTranslatedCoverPatchSource_measurable (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) :
    MeasurableSet (nativeTranslatedCoverPatchSource S q₀ s Q) :=
  (hQ.image (ASDGeometry.normalUniformizingCoordinates_continuous nu)).measurableSet.inter
    (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀).open_source.measurableSet

include hS in
theorem nativeTranslatedCoverPatchSource_has_cover (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (Q : Set (Model 4)) (y : Model 4)
    (hy : y ∈ nativeTranslatedCoverPatchSource S q₀ s Q) :
    ∃ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q ∧ ASDGeometry.normalUniformizingCoordinates nu z.val = y := by
  obtain ⟨⟨w,hw,hwy⟩,hys⟩ := hy
  have hws : w ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
    rw [← actualNormalCover_source_preimage S.completion nu (S.atlas.charts s).chart q₀]
    change ASDGeometry.normalUniformizingCoordinates nu w ∈
      (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source
    rw [hS.atlasReduction.1 s,hwy]
    exact hys
  exact ⟨⟨w,hws⟩,hw,hwy⟩

include hS in
theorem nativeTranslatedCoverBase_eq_normalChart (side : Bool)
    (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    nativeTranslatedCoverBase S side anchor c hc q₀ s z.val =
      nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s
        (ASDGeometry.normalUniformizingCoordinates nu z.val) := by
  rw [nativeTranslatedCoverBase_apply]
  change nativePhysicalEndTranslation S.completion side anchor c hc
    (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) =
    nativePhysicalEndTranslation S.completion side anchor c hc
      (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀
        (ASDGeometry.normalUniformizingCoordinates nu z.val))
  rw [← hS.atlasReduction.1 s,actualNormalCover_chart_point S.completion nu
    (S.atlas.charts s).chart q₀ z]

include hS in
theorem nativeTranslatedCoverPatchSource_preimage_mem
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (Q : Set (Model 4))
    (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : Model 4) (hz : z ∈ Q) (hn : ASDGeometry.normalProjection z ≠ 0) :
    z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹' nativeTranslatedCoverPatchSource S q₀ s Q := by
  refine ⟨mem_image_of_mem _ hz,?_⟩
  have ho := actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
    (S.atlas.charts s).chart z (hsub hz) hn
  rw [← actualNormalCover_source_preimage S.completion nu (S.atlas.charts s).chart q₀] at ho
  simpa only [Set.mem_preimage,hS.atlasReduction.1 s] using ho

include hS in
theorem nativeTranslatedCoverPatchSource_end (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (Q : Set (Model 4)) (side : Bool)
    (hend : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈
        actualEndOpen S.completion side)
    (ht : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → 1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val) :
    ∀ y ∈ nativeTranslatedCoverPatchSource S q₀ s Q,
      (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀ y).val ∈
        actualEndOpen S.completion side ∧
      1 < actualAttachedTime d
        (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀ y).val := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := nativeTranslatedCoverPatchSource_has_cover S hS q₀ s Q y hy
  rw [← hS.atlasReduction.1 s,actualNormalCover_chart_point S.completion nu
    (S.atlas.charts s).chart q₀ z]
  exact ⟨hend z hz,ht z hz⟩

include hS in
/-- One finite original geometric constant controls the scalar integral
on the full compact cover support by the SAME translated physical patch.
It precedes both the shift and the physical scalar integrand. -/
theorem nativeTranslatedCoverPatch_lintegral_le
    (μ : ASDGeometry.VolumeMeasure S.completion)
    (hμ : ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric μ)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈
        actualEndOpen S.completion side)
    (ht : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → 1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (F : ASDGeometry.Complement S.completion → ℝ≥0∞), Measurable F →
      (∫⁻ z in Q, F (nativeTranslatedCoverBase S side anchor c hc q₀ s z)) ≤
        L * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
          nativeTranslatedCoverPatchSource S q₀ s Q, F q ∂μ := by
  classical
  let A := nativeTranslatedCoverPatchSource S q₀ s Q
  have hA : MeasurableSet A := nativeTranslatedCoverPatchSource_measurable S q₀ s Q hQ
  have hpre : MeasurableSet (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A) :=
    hA.preimage (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable
  have hAs : A ⊆ (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀).source :=
    inter_subset_right
  have hAQ : A ⊆ ASDGeometry.normalUniformizingCoordinates nu '' Q := inter_subset_left
  have hAe := nativeTranslatedCoverPatchSource_end S hS q₀ s Q side hend ht
  obtain ⟨L,U,hL,hU,hbound⟩ := nativeTranslatedNormalCover_compact_integral_comparison
    S.completion nu S.metricData hS.metric μ hμ side anchor q₀ s
    (ASDGeometry.normalUniformizingCoordinates nu '' Q)
    (hQ.image (ASDGeometry.normalUniformizingCoordinates_continuous nu))
  refine ⟨L,hL,?_⟩
  intro c hc F hF
  let e := nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s
  calc
    _ = ∫⁻ z in Q, (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A).indicator
        (fun z => F (e (ASDGeometry.normalUniformizingCoordinates nu z))) z := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hQ.measurableSet,
        ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
      rw [indicator_of_mem (nativeTranslatedCoverPatchSource_preimage_mem S hS q₀ s Q hsub z hz hn)]
      congr 1
      exact nativeTranslatedCoverBase_eq_normalChart S hS side anchor c hc q₀ s
        ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
          (S.atlas.charts s).chart z (hsub hz) hn⟩
    _ ≤ ∫⁻ z, (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A).indicator
        (fun z => F (e (ASDGeometry.normalUniformizingCoordinates nu z))) z :=
      setLIntegral_le_lintegral Q _
    _ = ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A,
        F (e (ASDGeometry.normalUniformizingCoordinates nu z)) := lintegral_indicator hpre _
    _ ≤ _ := (hbound c hc A hA hAQ hAs (fun y hy => (hAe y hy).1)
      (fun y hy => (hAe y hy).2) F hF).1

end KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverPatch
