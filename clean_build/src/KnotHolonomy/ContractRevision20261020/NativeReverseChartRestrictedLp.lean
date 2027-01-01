import KnotHolonomy.ContractRevision20261020.NativeChartRestrictedLp

/-! Reverse transfer from the literal compact restriction of the ORIGINAL
metric measure to Euclidean chart measure. The estimate needs measurability
only for the actual function being estimated on that same restriction.
For convergence of differences this measurability follows eventually from
the given eLpNorm convergence; the two individual arrays need not be
measurable. This is essential when the same Fref cancels in a curvature
difference but its preferred pointwise frame has no measurable selector. -/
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
local instance nativeReverseRestrictedChartMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeReverseRestrictedChartBorel :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- The actual lower density estimate restricted to precisely the same C
on both sides. -/
theorem actualCompactChart_measure_restricted_lower_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hsub : C ⊆ (extChartAt (𝓡 4) q).target) :
    ∃ R : ℝ≥0∞, R ≠ ⊤ ∧
      (volume : Measure (Model 4)).restrict C ≤
        R • ((Measure.map (extChartAt (𝓡 4) q)
          (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C) := by
  obtain ⟨R,hR,hbound⟩ := actualCompactChart_measure_bound G g μ hμ q C hC hsub
  refine ⟨R,hR,?_⟩
  have h := Measure.restrict_mono_measure hbound C
  simpa only [Measure.restrict_smul, Measure.restrict_restrict_of_subset (subset_rfl : C ⊆ C)] using h

/-- The finite constant is fixed before the function. Only measurability
on the literal original compact chart restriction is required. -/
theorem actualCompactChart_eLpNorm_pullback_native_restrict_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    (p : ℝ≥0∞) {B : Type*} [NormedAddCommGroup B] :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ f : ASDGeometry.Complement G → B,
      AEStronglyMeasurable f ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
        ((extChartAt (𝓡 4) q) ⁻¹' C)) →
      eLpNorm (fun z => f ((extChartAt (𝓡 4) q).symm z)) p (volume.restrict C) ≤
        L * eLpNorm f p ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
          ((extChartAt (𝓡 4) q) ⁻¹' C)) := by
  obtain ⟨R,hR,hmeasure⟩ :=
    actualCompactChart_measure_restricted_lower_bound G g μ hμ q C hC hsub
  refine ⟨R ^ (1 / p).toReal,
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hR,?_⟩
  intro f hf
  have hfm : AEStronglyMeasurable f
      (Measure.map (extChartAt (𝓡 4) q).symm
        ((Measure.map (extChartAt (𝓡 4) q)
          (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C)) := by
    rw [actualInverseChart_restricted_pushforward G g μ hμ q C hC.measurableSet]
    exact hf
  have heq := eLpNorm_map_measure (p := p) hfm
    ((actualInverseChart_aemeasurable G g μ hμ q).restrict (s := C))
  rw [actualInverseChart_restricted_pushforward G g μ hμ q C hC.measurableSet] at heq
  calc
    _ ≤ R ^ (1 / p).toReal *
        eLpNorm (fun z => f ((extChartAt (𝓡 4) q).symm z)) p
          ((Measure.map (extChartAt (𝓡 4) q)
            (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C) :=
      eLpNorm_le_of_measure_le_smul hmeasure
    _ = _ := by rw [heq]; rfl

/-- Convergence of the SAME actual errors on the actual restricted measure
implies their inverse-chart convergence. No individual-array measurability
and no global Lp membership are additional hypotheses. -/
theorem actualCompactChart_pullback_native_restrict_tendsto
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    (p : ℝ≥0∞) {B : Type*} [NormedAddCommGroup B]
    (errors : ℕ → ASDGeometry.Complement G → B)
    (hconv : Tendsto (fun N => eLpNorm (errors N) p
      ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
        ((extChartAt (𝓡 4) q) ⁻¹' C))) atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm
      (fun z => errors N ((extChartAt (𝓡 4) q).symm z)) p (volume.restrict C))
      atTop (𝓝 0) := by
  obtain ⟨L,hL,hbound⟩ :=
    actualCompactChart_eLpNorm_pullback_native_restrict_bound G g μ hμ q C hC hsub p (B := B)
  have hright : Tendsto (fun N => L * eLpNorm (errors N) p
      ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
        ((extChartAt (𝓡 4) q) ⁻¹' C))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hL)
  have hsmall : ∀ᶠ N : ℕ in atTop, eLpNorm (errors N) p
      ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
        ((extChartAt (𝓡 4) q) ⁻¹' C)) < 1 :=
    (tendsto_order.mp hconv).2 1 zero_lt_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [hsmall] with N hN
  exact hbound (errors N)
    ((show MemLp (errors N) p ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
      ((extChartAt (𝓡 4) q) ⁻¹' C)) from hN.trans (by simp)).aestronglyMeasurable)

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
