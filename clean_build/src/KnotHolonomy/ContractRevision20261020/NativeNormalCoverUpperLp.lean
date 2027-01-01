import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEPullback
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The reverse quantitative comparison sends a full-cover Sobolev
estimate to the original physical normal patch. Its finite density
constant is computed from the same original surface metric on a compact
normal-coordinate set, and the full angular covering is retained. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverUpperLp
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeNormalCoverAEPullback NativeNormalComplementChart NativeNormalChartVolume
open NativeNormalSurfaceDensityBounds

theorem actualNormalSurfaceDensity_compact_upper_bound (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ Q, actualNormalSurfaceDensity nu b z ≤ B := by
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn
    (actualNormalSurfaceDensity_continuous nu b).continuousOn
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz
  calc
    _ ≤ ‖actualNormalSurfaceDensity nu b z‖ := by
      simpa only [Real.norm_eq_abs] using le_abs_self (actualNormalSurfaceDensity nu b z)
    _ ≤ M := hM z hz
    _ ≤ _ := le_max_right _ _

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualNormalCover_compact_lintegral_upper_bound (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (S : Set (Model 4)), MeasurableSet S → S ⊆ Q →
      S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source →
      ∀ (f : ASDGeometry.Complement G → ℝ≥0∞), AEMeasurable f
        (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S)) →
      (∫⁻ q in actualNormalComplementChart G (D.normalCharts s) q₀ '' S, f q ∂μ) ≤
        ENNReal.ofReal B * ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
          f (actualNormalComplementChart G (D.normalCharts s) q₀
            (ASDGeometry.normalUniformizingCoordinates nu z)) := by
  obtain ⟨B,hB,hbound⟩ := actualNormalSurfaceDensity_compact_upper_bound nu (D.surfaceMetrics s) Q hQ
  refine ⟨B,hB,?_⟩
  intro S hS hSQ hsource f hf
  rw [← actualNormalCover_lintegral_density_ae G nu hnu D hD μ hμ q₀ s S hS hsource f hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (hS.preimage
    (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable)] with z hz
  apply _root_.mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have h := hbound (ASDGeometry.normalUniformizingCoordinates nu z) (hSQ hz)
  simpa only [actualNormalSurfaceDensity_uniformizing] using h

variable {W V : Type*} [NormedAddCommGroup W] [NormedAddCommGroup V]

/-- The upstairs quantity can be the SAME full-cover scalar extension
multiplied by a cutoff which is one over this actual physical patch. -/
theorem actualNormalCover_physical_eLpNorm_le_fullCover (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (S : Set (Model 4)), MeasurableSet S → S ⊆ Q →
      S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source →
      ∀ (p : ℝ≥0∞), p ≠ 0 → p ≠ ⊤ →
      ∀ (phi : ASDGeometry.Complement G → W), AEStronglyMeasurable phi
        (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S)) →
      ∀ (F : Model 4 → V), AEStronglyMeasurable F volume →
      (∀ z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
        ‖phi (actualNormalComplementChart G (D.normalCharts s) q₀
          (ASDGeometry.normalUniformizingCoordinates nu z))‖ ≤ ‖F z‖) →
      eLpNorm phi p (μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ '' S)) ≤
        ENNReal.ofReal B ^ (1 / p.toReal) * eLpNorm F p volume := by
  obtain ⟨B,hB,hbound⟩ := actualNormalCover_compact_lintegral_upper_bound G nu hnu D hD μ hμ q₀ s Q hQ
  refine ⟨B,hB,?_⟩
  intro S hS hSQ hsource p hp0 hptop phi hphi F hF hpoint
  have hpow := hbound S hS hSQ hsource (fun q => ‖phi q‖ₑ ^ p.toReal)
    (hphi.enorm.pow_const p.toReal)
  have hcmp : (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
      ‖phi (actualNormalComplementChart G (D.normalCharts s) q₀
        (ASDGeometry.normalUniformizingCoordinates nu z))‖ₑ ^ p.toReal) ≤
      ∫⁻ z, ‖F z‖ₑ ^ p.toReal := by
    calc
      _ ≤ ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S, ‖F z‖ₑ ^ p.toReal := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hS.preimage
          (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable)] with z hz
        apply ENNReal.rpow_le_rpow _ ENNReal.toReal_nonneg
        exact enorm_le_iff_norm_le.mpr (hpoint z hz)
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have h := hpow.trans (_root_.mul_le_mul_right hcmp (ENNReal.ofReal B))
  have hr : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hphi,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hF,
    ← ENNReal.mul_rpow_of_nonneg _ _ hr]
  exact ENNReal.rpow_le_rpow h hr

#print axioms actualNormalCover_compact_lintegral_upper_bound
#print axioms actualNormalCover_physical_eLpNorm_le_fullCover

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverUpperLp
