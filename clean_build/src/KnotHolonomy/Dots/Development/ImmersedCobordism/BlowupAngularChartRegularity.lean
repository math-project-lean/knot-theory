import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupAngularChartFormula

/-! # Smooth angular-chart covectors off the actual zero fiber -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupAngularCoordinateForm (v : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  (1 / (2 * Real.pi)) •
    (Complex.imCLM.comp (v.2⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℂ) +
      (tautologicalLocalConnectionForm v.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem blowupAngularCoordinateForm_apply (v h : ℂ × ℂ) :
    blowupAngularCoordinateForm v h =
      ((h.2 / v.2).im + tautologicalLocalConnectionForm v.1 h.1) / (2 * Real.pi) := by
  change (1 / (2 * Real.pi)) * ((v.2⁻¹ * h.2).im + tautologicalLocalConnectionForm v.1 h.1) = _
  rw [div_eq_mul_inv h.2, mul_comm h.2]
  ring

theorem localBlowupAngularChart_north_eq (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    localBlowupAngularChart northBlowupFrom v = blowupAngularCoordinateForm v := by
  apply ContinuousLinearMap.ext
  intro h
  rw [localBlowupAngularChart_north_formula v h hu, blowupAngularCoordinateForm_apply]

theorem localBlowupAngularChart_south_eq (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    localBlowupAngularChart southBlowupFrom v = blowupAngularCoordinateForm v := by
  apply ContinuousLinearMap.ext
  intro h
  rw [localBlowupAngularChart_south_formula v h hu, blowupAngularCoordinateForm_apply]

theorem blowupAngularCoordinateForm_smoothAt (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    ContDiffAt ℝ ∞ blowupAngularCoordinateForm v := by
  have hi : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => w.2⁻¹) v := contDiffAt_snd.inv hu
  have hf : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ =>
      Complex.imCLM.comp (w.2⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℂ)) v :=
    contDiffAt_const.clm_comp (hi.smul contDiffAt_const)
  have ha : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ =>
      (tautologicalLocalConnectionForm w.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) v :=
    (tautologicalLocalConnectionForm_smooth.contDiffAt.comp v contDiffAt_fst).clm_comp contDiffAt_const
  exact (hf.add ha).const_smul (1 / (2 * Real.pi) : ℝ)

theorem localBlowupAngularChart_north_smoothAt (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    ContDiffAt ℝ ∞ (localBlowupAngularChart northBlowupFrom) v := by
  apply (blowupAngularCoordinateForm_smoothAt v hu).congr_of_eventuallyEq
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hu] with w hw
  exact localBlowupAngularChart_north_eq w hw

theorem localBlowupAngularChart_south_smoothAt (v : ℂ × ℂ) (hu : v.2 ≠ 0) :
    ContDiffAt ℝ ∞ (localBlowupAngularChart southBlowupFrom) v := by
  apply (blowupAngularCoordinateForm_smoothAt v hu).congr_of_eventuallyEq
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hu] with w hw
  exact localBlowupAngularChart_south_eq w hw

end KnotHolonomy.Dots.Development.ImmersedCobordism
