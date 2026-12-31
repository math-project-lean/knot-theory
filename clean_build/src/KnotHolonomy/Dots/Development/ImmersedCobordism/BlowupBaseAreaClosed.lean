import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupBaseAreaChart
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Closedness of the actual base-area pullback in both local charts -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem complex_three_covector_eq_zero (A : ℂ [⋀^Fin 3]→L[ℝ] ℝ) : A = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply A.toAlternatingMap.map_linearDependent
  intro h
  have hl := h.fintype_card_le_finrank
  norm_num [Complex.finrank_real_complex] at hl

theorem localBlowupBaseAreaChart_north_closed (v : ℂ × ℂ) :
    extDeriv (localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom) v = 0 := by
  have he : localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom =
      fun w : ℂ × ℂ => (exceptionalSphereAreaChart northSphere w.1).compContinuousLinearMap
        (fderiv ℝ (Prod.fst : ℂ × ℂ → ℂ) w) := by
    funext w
    rw [localBlowupBaseAreaChart_north, (hasFDerivAt_fst (𝕜 := ℝ)).fderiv]
  rw [he, extDeriv_pullback (exceptionalSphereAreaChart_north_smooth.differentiable (by simp) v.1)
    (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ) v) (by simp),
    complex_three_covector_eq_zero (extDeriv (exceptionalSphereAreaChart northSphere) v.1)]
  apply ContinuousAlternatingMap.ext
  intro t
  rfl

theorem localBlowupBaseAreaChart_south_closed (v : ℂ × ℂ) :
    extDeriv (localBlowupTwoFormChart localBlowupBaseAreaForm southBlowupFrom) v = 0 := by
  have he : localBlowupTwoFormChart localBlowupBaseAreaForm southBlowupFrom =
      localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom := by
    funext w
    rw [localBlowupBaseAreaChart_north, localBlowupBaseAreaChart_south,
      exceptionalSphereAreaChart_north, exceptionalSphereAreaChart_south]
  rw [he]
  exact localBlowupBaseAreaChart_north_closed v

end KnotHolonomy.Dots.Development.ImmersedCobordism
