import Incoming809Topology
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
noncomputable section
set_option autoImplicit false
open Set Function Manifold Metric
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01.Compact809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
abbrev EndModel := (𝓡 3).prod (modelWithCornersSelf ℝ ℝ)

theorem incomingOrdinary_radius_pos (y : incomingAnnulus) : 0 < ‖y.val‖ := by
  have hp : dist y.val (0 : E4) ∈ Ioo (1/2 : ℝ) 1 := y.property
  rw [dist_zero_right] at hp
  exact lt_trans (by norm_num) hp.1

/-- The exact inverse of the retained physical radial collar, not an inverse
of a branched normal projection. No divisor point is excluded. -/
theorem incomingOrdinary_inverse_values (b : ℝ) (hb : 0 < b) (y : incomingAnnulus) :
    let p := (incomingCollarHomeomorph b hb).symm y
    (p.1 : E4) = ‖y.val‖⁻¹ • y.val ∧ p.2.val = 2*b*(1 - ‖y.val‖) := by
  dsimp only
  let H := incomingCollarHomeomorph b hb
  let p := H.symm y
  let r := 1 - p.2.val / (2*b)
  have hr : 0 < r := lt_trans (by norm_num) (incomingRadiusClock b hb p.2).property.1
  have he : y.val = r • (p.1 : E4) := by
    have hv := incomingCollarHomeomorph_value b hb p
    have hh : H p = y := H.apply_symm_apply y
    change (H p).val = r • (p.1 : E4) at hv
    rwa [hh] at hv
  have hunit : ‖(p.1 : E4)‖ = 1 := by
    have h : (p.1 : E4) ∈ sphere (0 : E4) 1 := p.1.property
    simpa only [mem_sphere, dist_zero_right] using h
  have hnorm : ‖y.val‖ = r := by rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hunit,mul_one]
  constructor
  · rw [hnorm,he,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  · rw [hnorm]
    dsimp [r]
    field_simp [hb.ne']
    <;> ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01.Compact809
