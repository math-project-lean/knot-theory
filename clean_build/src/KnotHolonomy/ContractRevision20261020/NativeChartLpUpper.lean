import KnotHolonomy.ContractRevision20261020.PositiveWeightCompactChartLp

/-! The reverse measure bound on each actual compact chart. Combined with
the original forward estimate, both local Lp norms use the SAME true metric
volume and the SAME chart; no alternate measure is silently introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeChartLpUpperMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeChartLpUpperBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualCompactChart_measure_upper_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target) :
    ∃ R : ℝ≥0∞, R ≠ ⊤ ∧
      (Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C ≤
        R • (volume : Measure (Model 4)).restrict C := by
  obtain ⟨c, upper, hc, hbounds⟩ :=
    NativeMetricCoordinates.actualChartDensity_compact_bounds g q C hC hsub
  let ρ : Model 4 → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g q z).det)
  have hsmall : ((volume : Measure (Model 4)).restrict C).withDensity ρ =
      (Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C := by
    rw [hμ q, restrict_withDensity (isOpen_extChartAt_target q).measurableSet,
      restrict_withDensity hC.measurableSet, Measure.restrict_restrict_of_subset hsub]
  refine ⟨ENNReal.ofReal upper, ENNReal.ofReal_ne_top, ?_⟩
  rw [← hsmall, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
  exact ENNReal.ofReal_le_ofReal (hbounds z hz).2

/-- The finite constant is fixed before the function and applies to the
literal original chart pushforward restricted to the same compact C. -/
theorem actualCompactChart_eLpNorm_upper_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    (p : ℝ≥0∞) {B : Type*} [NormedAddCommGroup B] :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ f : Model 4 → B,
      eLpNorm f p
        ((Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C) ≤
      L * eLpNorm f p (volume.restrict C) := by
  obtain ⟨R, hR, hbound⟩ := actualCompactChart_measure_upper_bound G g μ hμ q C hC hsub
  refine ⟨R ^ (1 / p).toReal,
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hR, ?_⟩
  intro f
  exact eLpNorm_le_of_measure_le_smul hbound

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
