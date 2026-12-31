import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupChartTransition

/-! # Actual two-chart smooth atlas on the inherited local blow-up topology -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem north_to_south_smooth : ContDiffOn ℝ ∞ (northBlowupChart.symm.trans southBlowupChart)
    (northBlowupChart.symm.trans southBlowupChart).source := by
  rw [north_to_south_source]
  apply blowupChartSwitch_smooth.congr
  intro v hv
  exact north_to_south_formula v hv

theorem south_to_north_smooth : ContDiffOn ℝ ∞ (southBlowupChart.symm.trans northBlowupChart)
    (southBlowupChart.symm.trans northBlowupChart).source := by
  rw [south_to_north_source]
  apply blowupChartSwitch_smooth.congr
  intro v hv
  exact south_to_north_formula v hv

/-- Every actual chart's self-transition equals the identity where it is defined. -/
theorem blowup_self_transition_smooth (e : OpenPartialHomeomorph LocalBlowup (ℂ × ℂ)) :
    ContDiffOn ℝ ∞ (e.symm.trans e) (e.symm.trans e).source := by
  apply contDiff_id.contDiffOn.congr
  intro v hv
  exact e.right_inv hv.1

/-- These two proven charts form an atlas on the existing subtype topology. -/
instance localBlowup_chartedSpace : ChartedSpace (ℂ × ℂ) LocalBlowup where
  atlas := {northBlowupChart, southBlowupChart}
  chartAt x := if blowupHeight x.val.2 ≠ -1 then northBlowupChart else southBlowupChart
  mem_chart_source x := by
    split_ifs with hx
    · exact hx
    · exact (localBlowupCharts_cover x).resolve_left hx
  chart_mem_atlas x := by
    split_ifs <;> simp

/-- Smooth compatibility is derived from the actual reciprocal/fiber overlap map. -/
instance localBlowup_isManifold : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ LocalBlowup := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ ({northBlowupChart, southBlowupChart} : Set _) at he
  change e' ∈ ({northBlowupChart, southBlowupChart} : Set _) at he'
  simp only [mem_insert_iff, mem_singleton_iff] at he he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id_eq, inter_univ, Function.id_comp, Function.comp_id]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact blowup_self_transition_smooth _
  · exact north_to_south_smooth
  · exact south_to_north_smooth
  · exact blowup_self_transition_smooth _

theorem northBlowupChart_mem_maximalAtlas : northBlowupChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ LocalBlowup := by
  apply IsManifold.subset_maximalAtlas
  change northBlowupChart ∈ ({northBlowupChart, southBlowupChart} : Set _)
  simp

theorem southBlowupChart_mem_maximalAtlas : southBlowupChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ LocalBlowup := by
  apply IsManifold.subset_maximalAtlas
  change southBlowupChart ∈ ({northBlowupChart, southBlowupChart} : Set _)
  simp

/-- Both globally defined inverse charts are genuinely smooth parameterizations. -/
theorem northBlowupFrom_smooth : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ northBlowupFrom := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas northBlowupChart_mem_maximalAtlas
  exact contMDiffOn_univ.mp h

theorem southBlowupFrom_smooth : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ southBlowupFrom := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas southBlowupChart_mem_maximalAtlas
  exact contMDiffOn_univ.mp h

end KnotHolonomy.Dots.Development.ImmersedCobordism
