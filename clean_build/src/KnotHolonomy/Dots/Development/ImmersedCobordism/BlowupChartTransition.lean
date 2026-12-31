import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLocalTopology

/-! # Checked overlap formulas of the actual local blow-up charts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem northSphere_height_eq_one_iff (z : ℂ) : blowupHeight (northSphere z) = 1 ↔ z = 0 := by
  rw [northSphere_height]
  constructor
  · intro h
    have hh := (div_eq_iff (sphere_chart_denominator_pos z).ne').mp h
    apply Complex.normSq_eq_zero.mp
    linarith
  · rintro rfl
    simp

theorem southSphere_height_eq_neg_one_iff (z : ℂ) : blowupHeight (southSphere z) = -1 ↔ z = 0 := by
  change -blowupHeight (northSphere z) = -1 ↔ z = 0
  rw [neg_inj, northSphere_height_eq_one_iff]

/-- Both pole complements give reciprocal complex slopes. -/
theorem northSlope_mul_southSlope (s : BlowupSphere)
    (hp : blowupHeight s ≠ -1) (hm : blowupHeight s ≠ 1) :
    northSlope s * southSlope s = 1 := by
  rw [northSlope, southSlope_formula]
  have hp' : (1 + (blowupHeight s : ℂ)) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + blowupHeight s ≠ 0 by intro h; apply hp; linarith)
  have hm' : (1 - (blowupHeight s : ℂ)) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - blowupHeight s ≠ 0 by intro h; apply hm; linarith)
  push_cast
  field_simp [hp', hm']
  linear_combination blowupComplex_mul_star s

theorem southSlope_northSphere (z : ℂ) (hz : z ≠ 0) : southSlope (northSphere z) = z⁻¹ := by
  have h := northSlope_mul_southSlope (northSphere z) (northSphere_height_ne_neg_one z)
    (fun hh => hz ((northSphere_height_eq_one_iff z).mp hh))
  rw [northSlope_northSphere] at h
  apply mul_left_cancel₀ hz
  rw [h, mul_inv_cancel₀ hz]

theorem northSlope_southSphere (z : ℂ) (hz : z ≠ 0) : northSlope (southSphere z) = z⁻¹ := by
  have h := northSlope_mul_southSlope (southSphere z)
    (fun hh => hz ((southSphere_height_eq_neg_one_iff z).mp hh)) (southSphere_height_ne_one z)
  rw [southSlope_southSphere] at h
  apply mul_right_cancel₀ hz
  rw [h, inv_mul_cancel₀ hz]

/-- The actual overlap switches base slope and tautological fiber by this formula. -/
def blowupChartSwitch (v : ℂ × ℂ) : ℂ × ℂ := (v.1⁻¹, v.1 * v.2)

theorem north_to_south_formula (v : ℂ × ℂ) (hv : v.1 ≠ 0) :
    southBlowupTo (northBlowupFrom v) = blowupChartSwitch v := by
  change (southSlope (northSphere v.1), v.2 * v.1) = (v.1⁻¹, v.1 * v.2)
  rw [southSlope_northSphere v.1 hv, mul_comm]

theorem south_to_north_formula (v : ℂ × ℂ) (hv : v.1 ≠ 0) :
    northBlowupTo (southBlowupFrom v) = blowupChartSwitch v := by
  change (northSlope (southSphere v.1), v.1 * v.2) = (v.1⁻¹, v.1 * v.2)
  rw [northSlope_southSphere v.1 hv]

theorem north_to_south_source : (northBlowupChart.symm.trans southBlowupChart).source =
    {v : ℂ × ℂ | v.1 ≠ 0} := by
  ext v
  change (v ∈ univ ∧ blowupHeight (northSphere v.1) ≠ 1) ↔ v.1 ≠ 0
  simp only [mem_univ, true_and, ne_eq, northSphere_height_eq_one_iff]

theorem south_to_north_source : (southBlowupChart.symm.trans northBlowupChart).source =
    {v : ℂ × ℂ | v.1 ≠ 0} := by
  ext v
  change (v ∈ univ ∧ blowupHeight (southSphere v.1) ≠ -1) ↔ v.1 ≠ 0
  simp only [mem_univ, true_and, ne_eq, southSphere_height_eq_neg_one_iff]

/-- Smoothness is proved on the actual nonzero-slope overlap. -/
theorem blowupChartSwitch_smooth :
    ContDiffOn ℝ ∞ blowupChartSwitch {v : ℂ × ℂ | v.1 ≠ 0} := by
  exact (contDiff_fst.contDiffOn.inv (fun _ hv => hv)).prodMk
    (contDiff_fst.mul contDiff_snd).contDiffOn

end KnotHolonomy.Dots.Development.ImmersedCobordism
