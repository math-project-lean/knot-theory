import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupSquareProductIntegral

/-! # The genuine intrinsic local four-form square integral -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem localBlowupCompactSquare_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : LocalBlowup => localBlowupFourFormRatio x (localBlowupCompactSquare b x)) canonicalLocalBlowupMeasure := by
  have hn : MeasurableEmbedding northBlowupFrom :=
    (northBlowupChart.symm.isOpenEmbedding (by rfl)).measurableEmbedding
  rw [canonicalLocalBlowupMeasure, hn.integrable_map_iff]
  change Integrable (fun v : ℂ × ℂ => localBlowupFourFormRatio (northBlowupFrom v)
    (localBlowupCompactSquare b (northBlowupFrom v))) canonicalBlowupCoordinateMeasure
  apply (integrable_withDensity_iff_integrable_smul' canonicalBlowupDensity_measurable
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  apply (blowupCompactSquareCoefficient_integrable b hb).congr
  filter_upwards [] with v
  rw [ENNReal.toReal_ofReal (canonicalBlowupDensity_pos v).le, smul_eq_mul]
  have h := localBlowupFourFormChartCoefficient_north (localBlowupCompactSquare b) v
  rw [localBlowupCompactSquare_north_coefficient b hb v] at h
  rw [h, mul_comm]

/-- An actual intrinsic local four-form integral, with genuine integrability established independently of its value. -/
theorem localBlowupCompactSquare_integral (b : ℝ) (hb : 0 < b) :
    (Integrable (fun x : LocalBlowup => localBlowupFourFormRatio x (localBlowupCompactSquare b x)) canonicalLocalBlowupMeasure) ∧
      localBlowupIntrinsicIntegral (localBlowupCompactSquare b) = -1 := by
  refine ⟨localBlowupCompactSquare_integrable b hb,?_⟩
  rw [localBlowupIntrinsicIntegral_north _ (localBlowupCompactSquare_integrable b hb)]
  simp_rw [localBlowupCompactSquare_north_coefficient b hb]
  exact blowupCompactSquareCoefficient_integral b hb

end KnotHolonomy.Dots.Development.ImmersedCobordism
