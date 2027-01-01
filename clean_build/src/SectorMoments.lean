import PlaneMass
import KnotHolonomy.ContractRevision20261109.SourceHeatFourierBridge

/-! The two moments of the normal Gaussian give the original real
sector density. The six curvature slots here are 01 02 03 23 31 12. -/
noncomputable section
namespace Knot036.Gaussian
open MeasureTheory Real
open KnotHolonomy.ContractRevision20261109.SourceHeatFourierBridge
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1150000

def normalTerm (θ X Y : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  ((4 * π) ^ 2)⁻¹ * ((X + (sin θ / 2 * Y) * planeQuadratic z) *
    planeGaussian ((1 - cos θ)/2) z)

theorem normalTerm_integral (θ X Y : ℝ) (hs : sin (θ/2) ≠ 0) :
    Integrable (normalTerm θ X Y) ∧
      (∫ z, normalTerm θ X Y z) =
        X / (16 * π * sin (θ/2)^2) + (sin θ/2 * Y) / (16 * π * sin (θ/2)^4) := by
  have ht : 1 - cos θ = 2 * sin (θ/2)^2 := by
    rw [show cos θ = cos (2*(θ/2)) by ring_nf, Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq (θ/2)]
  have hθ : cos θ < 1 := sub_pos.mp (by rw [ht]; positivity)
  obtain ⟨h₁,h₂⟩ := planeGaussian_angle_mass θ X (sin θ / 2 * Y) hθ
  refine ⟨h₁.const_mul _, ?_⟩
  unfold normalTerm
  rw [integral_const_mul,h₂,ht]
  field_simp [Real.pi_ne_zero,hs]
  <;> ring

theorem sector_moments (q : ℕ) (θ x y c X Y : ℝ)
    (hs : sin (θ/2) ≠ 0)
    (hX : X = 2 * (1 - cos θ) * (-2 * π * x + -2 * π * y) * (2 * cos (q*θ) - 2) +
      (-4 * sin θ) * (8 * π * sin (q*θ) * c))
    (hY : Y = 2 * sin θ * (-2 * π * y) * (2 * cos (q*θ) - 2)) :
    (∫ z, normalTerm θ X Y z) = sectorDensity q θ x y c := by
  have ht : 1 - cos θ = 2 * sin (θ/2)^2 := by
    rw [show cos θ = cos (2*(θ/2)) by ring_nf, Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq (θ/2)]
  have hu : sin θ = 2 * sin (θ/2) * cos (θ/2) := by
    rw [← Real.sin_two_mul, show 2*(θ/2)=θ by ring]
  have hp := Real.sin_sq_add_cos_sq (θ/2)
  rw [(normalTerm_integral θ X Y hs).2,hX,hY,ht,hu,sectorDensity,Real.cot_eq_cos_div_sin]
  field_simp [Real.pi_ne_zero,hs]
  rw [show cos (θ/2)^2 = 1 - sin (θ/2)^2 by linarith only [hp]]
  ring

#print axioms normalTerm_integral
#print axioms sector_moments
end Knot036.Gaussian
end
