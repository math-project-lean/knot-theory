import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupFourVolumeCoordinates

/-! # Literal full chart laws for the global canonical volume covectors -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem north_chart_volume_self (v : ℂ × ℂ) :
    localBlowupFourFormChart (localBlowupChartVolume northBlowupChart) northBlowupFrom v =
      canonicalBlowupDensity v • complexPairVolume := by
  have hn : northBlowupFrom v ∈ northBlowupChart.source := northSphere_height_ne_neg_one v.1
  have hf := ((contMDiffOn_of_mem_maximalAtlas northBlowupChart_mem_maximalAtlas).contMDiffAt
    (northBlowupChart.open_source.mem_nhds hn)).mdifferentiableAt (by simp)
  rw [localBlowupChartVolume_chart _ _ _ hf ((northBlowupFrom_smooth v).mdifferentiableAt (by simp))]
  have he : northBlowupChart ∘ northBlowupFrom = (id : (ℂ × ℂ) → ℂ × ℂ) := funext northBlowupTo_from
  rw [he, fderiv_id]
  change (canonicalBlowupDensity (northBlowupTo (northBlowupFrom v)) * _) • complexPairVolume = _
  rw [northBlowupTo_from]
  simp

theorem south_chart_volume_self (v : ℂ × ℂ) :
    localBlowupFourFormChart (localBlowupChartVolume southBlowupChart) southBlowupFrom v =
      canonicalBlowupDensity v • complexPairVolume := by
  have hs : southBlowupFrom v ∈ southBlowupChart.source := southSphere_height_ne_one v.1
  have hf := ((contMDiffOn_of_mem_maximalAtlas southBlowupChart_mem_maximalAtlas).contMDiffAt
    (southBlowupChart.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  rw [localBlowupChartVolume_chart _ _ _ hf ((southBlowupFrom_smooth v).mdifferentiableAt (by simp))]
  have he : southBlowupChart ∘ southBlowupFrom = (id : (ℂ × ℂ) → ℂ × ℂ) := funext southBlowupTo_from
  rw [he, fderiv_id]
  change (canonicalBlowupDensity (southBlowupTo (southBlowupFrom v)) * _) • complexPairVolume = _
  rw [southBlowupTo_from]
  simp

theorem north_chart_volume_south (v : ℂ × ℂ) (hv : v.1 ≠ 0) :
    localBlowupFourFormChart (localBlowupChartVolume northBlowupChart) southBlowupFrom v =
      canonicalBlowupDensity v • complexPairVolume := by
  have hn : southBlowupFrom v ∈ northBlowupChart.source :=
    fun h => hv ((southSphere_height_eq_neg_one_iff v.1).mp h)
  have hf := ((contMDiffOn_of_mem_maximalAtlas northBlowupChart_mem_maximalAtlas).contMDiffAt
    (northBlowupChart.open_source.mem_nhds hn)).mdifferentiableAt (by simp)
  rw [localBlowupChartVolume_chart _ _ _ hf ((southBlowupFrom_smooth v).mdifferentiableAt (by simp))]
  have he : northBlowupChart ∘ southBlowupFrom =ᶠ[𝓝 v] blowupChartSwitch := by
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hv] with w hw
    exact south_to_north_formula w hw
  rw [he.fderiv_eq]
  have hc : northBlowupChart (southBlowupFrom v) = blowupChartSwitch v := south_to_north_formula v hv
  rw [hc, ← canonicalBlowupDensity_transition v hv]

theorem canonicalLocalBlowupVolume_north_chart (v : ℂ × ℂ) :
    localBlowupFourFormChart canonicalLocalBlowupVolume northBlowupFrom v =
      canonicalBlowupDensity v • complexPairVolume := by
  have hh : blowupHeight (localBlowupSphere (northBlowupFrom v)) ≠ -1 := northSphere_height_ne_neg_one v.1
  unfold localBlowupFourFormChart
  rw [canonicalLocalBlowupVolume, ite_eq_left hh]
  exact north_chart_volume_self v

theorem canonicalLocalBlowupVolume_south_chart (v : ℂ × ℂ) :
    localBlowupFourFormChart canonicalLocalBlowupVolume southBlowupFrom v =
      canonicalBlowupDensity v • complexPairVolume := by
  by_cases hv : v.1 = 0
  · have hh : ¬blowupHeight (localBlowupSphere (southBlowupFrom v)) ≠ -1 := by
      change ¬blowupHeight (southSphere v.1) ≠ -1
      rw [(southSphere_height_eq_neg_one_iff v.1).mpr hv]
      simp
    unfold localBlowupFourFormChart
    rw [canonicalLocalBlowupVolume, ite_eq_right hh]
    exact south_chart_volume_self v
  · have hh : blowupHeight (localBlowupSphere (southBlowupFrom v)) ≠ -1 :=
      fun h => hv ((southSphere_height_eq_neg_one_iff v.1).mp h)
    unfold localBlowupFourFormChart
    rw [canonicalLocalBlowupVolume, ite_eq_left hh]
    exact north_chart_volume_south v hv

theorem canonicalLocalBlowupVolume_north_smooth :
    ContDiff ℝ ∞ (localBlowupFourFormChart canonicalLocalBlowupVolume northBlowupFrom) := by
  rw [funext canonicalLocalBlowupVolume_north_chart]
  exact canonicalBlowupDensity_smooth.smul contDiff_const

theorem canonicalLocalBlowupVolume_south_smooth :
    ContDiff ℝ ∞ (localBlowupFourFormChart canonicalLocalBlowupVolume southBlowupFrom) := by
  rw [funext canonicalLocalBlowupVolume_south_chart]
  exact canonicalBlowupDensity_smooth.smul contDiff_const


theorem canonicalLocalBlowupVolume_north_positive (v : ℂ × ℂ) :
    0 < localBlowupFourFormChart canonicalLocalBlowupVolume northBlowupFrom v complexPairRealBasis := by
  rw [canonicalLocalBlowupVolume_north_chart, ContinuousAlternatingMap.smul_apply, complexPairVolume_basis]
  simpa only [smul_eq_mul, mul_one] using canonicalBlowupDensity_pos v

theorem canonicalLocalBlowupVolume_south_positive (v : ℂ × ℂ) :
    0 < localBlowupFourFormChart canonicalLocalBlowupVolume southBlowupFrom v complexPairRealBasis := by
  rw [canonicalLocalBlowupVolume_south_chart, ContinuousAlternatingMap.smul_apply, complexPairVolume_basis]
  simpa only [smul_eq_mul, mul_one] using canonicalBlowupDensity_pos v


theorem canonicalLocalBlowupVolume_ne_zero (x : LocalBlowup) : canonicalLocalBlowupVolume x ≠ 0 := by
  intro hx
  rcases localBlowupCharts_cover x with hn | hs
  · have he := northBlowupFrom_to x hn
    have hp : 0 < localBlowupFourFormChart canonicalLocalBlowupVolume northBlowupFrom (northBlowupTo x) complexPairRealBasis := by
      rw [canonicalLocalBlowupVolume_north_chart, ContinuousAlternatingMap.smul_apply, complexPairVolume_basis]
      simpa only [smul_eq_mul, mul_one] using (canonicalBlowupDensity_pos _)
    unfold localBlowupFourFormChart at hp
    rw [he,hx] at hp
    simp at hp
  · have he := southBlowupFrom_to x hs
    have hp : 0 < localBlowupFourFormChart canonicalLocalBlowupVolume southBlowupFrom (southBlowupTo x) complexPairRealBasis := by
      rw [canonicalLocalBlowupVolume_south_chart, ContinuousAlternatingMap.smul_apply, complexPairVolume_basis]
      simpa only [smul_eq_mul, mul_one] using (canonicalBlowupDensity_pos _)
    unfold localBlowupFourFormChart at hp
    rw [he,hx] at hp
    simp at hp

end KnotHolonomy.Dots.Development.ImmersedCobordism
