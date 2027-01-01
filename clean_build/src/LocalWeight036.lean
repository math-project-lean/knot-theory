import ComplexBall036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set
open MeasureTheory
open scoped ContDiff
open Knot036.Chart

theorem weighted_ball (b : Plane) {r : ℝ} (hr : 0 < r) (ρ : Plane → ℝ)
    (hc : ContinuousOn ρ (Metric.closedBall b r)) (hp : ∀ z ∈ Metric.closedBall b r, 0 < ρ z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : Plane → ℂ,
      (∀ z ∈ Metric.closedBall b r, ContDiffAt ℝ 1 f z) → ∃ c : ℂ,
        (∫ z in Metric.closedBall b r, ρ z * ‖f z - c‖ ^ 2 ∂volume) ≤
          K * ∫ z in Metric.closedBall b r, ρ z * ‖fderiv ℝ f z‖ ^ 2 ∂volume := by
  let S := Metric.closedBall b r
  have hS : IsCompact S := isCompact_closedBall b r
  have hNonempty : S.Nonempty := ⟨b, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨lo, hlo, hMin⟩ := hS.exists_isMinOn hNonempty hc
  obtain ⟨hi, hhi, hMax⟩ := hS.exists_isMaxOn hNonempty hc
  have hLo : 0 < ρ lo := hp lo hlo
  have hHi : 0 ≤ ρ hi := (hp hi hhi).le
  obtain ⟨K, hK, hBall⟩ := complex_ball b hr
  refine ⟨ρ hi * K / ρ lo, div_nonneg (mul_nonneg hHi hK) hLo.le, ?_⟩
  intro f hf
  obtain ⟨c, hPlain⟩ := hBall f hf
  refine ⟨c, ?_⟩
  let oscillation (z : Plane) : ℝ := ‖f z - c‖ ^ 2
  let energy (z : Plane) : ℝ := ‖fderiv ℝ f z‖ ^ 2
  let D := ∫ z in S, energy z ∂volume
  let Dρ := ∫ z in S, ρ z * energy z ∂volume
  have hF : ContinuousOn f S := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hDeriv : ContinuousOn (fderiv ℝ f) S := fun z hz =>
    ((hf z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have hOsc : ContinuousOn oscillation S := (hF.sub continuousOn_const).norm.pow 2
  have hEnergy : ContinuousOn energy S := hDeriv.norm.pow 2
  have hUpper : (∫ z in S, ρ z * oscillation z ∂volume) ≤
      ρ hi * (∫ z in S, oscillation z ∂volume) := by
    calc
      _ ≤ ∫ z in S, ρ hi * oscillation z ∂volume := by
        refine setIntegral_mono_on ((hc.mul hOsc).integrableOn_compact hS)
          ((hOsc.integrableOn_compact hS).const_mul _) hS.measurableSet (fun z hz => ?_)
        exact mul_le_mul_of_nonneg_right (hMax hz) (sq_nonneg ‖f z - c‖)
      _ = _ := integral_const_mul _ _
  have hLower : ρ lo * D ≤ Dρ := by
    calc
      _ = ∫ z in S, ρ lo * energy z ∂volume := (integral_const_mul _ _).symm
      _ ≤ _ := by
        refine setIntegral_mono_on ((hEnergy.integrableOn_compact hS).const_mul _)
          ((hc.mul hEnergy).integrableOn_compact hS) hS.measurableSet (fun z hz => ?_)
        exact mul_le_mul_of_nonneg_right (hMin hz) (sq_nonneg ‖fderiv ℝ f z‖)
  have hEnergyBound : D ≤ Dρ / ρ lo := (le_div_iff₀ hLo).mpr (by
    rw [mul_comm D (ρ lo)]
    exact hLower)
  change (∫ z in S, ρ z * oscillation z ∂volume) ≤ (ρ hi * K / ρ lo) * Dρ
  calc
    _ ≤ ρ hi * (∫ z in S, oscillation z ∂volume) := hUpper
    _ ≤ ρ hi * (K * D) := mul_le_mul_of_nonneg_left hPlain hHi
    _ = (ρ hi * K) * D := (mul_assoc _ _ _).symm
    _ ≤ (ρ hi * K) * (Dρ / ρ lo) :=
      mul_le_mul_of_nonneg_left hEnergyBound (mul_nonneg hHi hK)
    _ = _ := by ring

#print axioms weighted_ball

end Knot036.Tail
end
