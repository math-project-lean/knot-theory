import KnotHolonomy.Dots.Development.SphereIntegration.TubeFiberDerivative

/-! Exact actual normal-fiber metric, including distinct radial and angular
factors. This is neither a flat product metric nor a native-volume formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap

/-- The actual radial scale satisfies its exact normalization identity. -/
theorem tubeScale_sq_mul (v : E2) : scale v ^ 2 * (1 + ‖v‖ ^ 2) = 1 := by
  have hd : denominator v ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [← hd, scale, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (denominator_pos v).ne')]

theorem tubeNumerator_inner_normal (K : Representative) (s : Circle) (v w : E2) :
    ⟪ambientPosition K s + normalDirections K s v, normalDirections K s w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [inner_add_left, ((normalPlane_mem_iff K s _).mp (normalDirections_mem K s w)).1,
    zero_add, (normalDirections K s).inner_map_map]

/-- Exact bilinear Gram law for the derivative of the actual normalized tube. -/
theorem tubeFiberDerivative_inner (K : Representative) (s : Circle) (v u w : E2) :
    ⟪tubeFiberDerivative K s v u, tubeFiberDerivative K s v w⟫_ℝ =
      scale v ^ 2 * ⟪u, w⟫_ℝ - scale v ^ 4 * ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ := by
  have hn : ⟪ambientPosition K s + normalDirections K s v,
      ambientPosition K s + normalDirections K s v⟫_ℝ = 1 + ‖v‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, numerator_norm_sq]
  have hrev (x : E2) : ⟪normalDirections K s x,
      ambientPosition K s + normalDirections K s v⟫_ℝ = ⟪v, x⟫_ℝ := by
    rw [real_inner_comm, tubeNumerator_inner_normal]
  simp only [tubeFiberDerivative_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, (normalDirections K s).inner_map_map,
    tubeNumerator_inner_normal, hrev, hn]
  calc
    _ = scale v ^ 2 * ⟪u, w⟫_ℝ + scale v ^ 4 * ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ *
      (scale v ^ 2 * (1 + ‖v‖ ^ 2) - 2) := by ring
    _ = _ := by rw [tubeScale_sq_mul]; ring

theorem tubeFiberDerivative_norm_sq (K : Representative) (s : Circle) (v w : E2) :
    ‖tubeFiberDerivative K s v w‖ ^ 2 =
      scale v ^ 2 * ‖w‖ ^ 2 - scale v ^ 4 * ⟪v, w⟫_ℝ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, pow_two, mul_assoc] using
    tubeFiberDerivative_inner K s v w w

/-- Radial squared length has the fourth power of the normalizing scale. -/
theorem tubeFiberDerivative_radial_norm_sq (K : Representative) (s : Circle) (v : E2) :
    ‖tubeFiberDerivative K s v v‖ ^ 2 = scale v ^ 4 * ‖v‖ ^ 2 := by
  rw [tubeFiberDerivative_norm_sq, real_inner_self_eq_norm_sq]
  have h := congrArg (fun x : ℝ => scale v ^ 2 * ‖v‖ ^ 2 * x) (tubeScale_sq_mul v)
  nlinarith only [h]

/-- An orthogonal angular direction has the second power of the scale. In
polar coordinates a direction of original length r therefore has length lambda*r. -/
theorem tubeFiberDerivative_orthogonal_norm_sq (K : Representative) (s : Circle) (v w : E2)
    (hvw : ⟪v, w⟫_ℝ = 0) :
    ‖tubeFiberDerivative K s v w‖ ^ 2 = scale v ^ 2 * ‖w‖ ^ 2 := by
  rw [tubeFiberDerivative_norm_sq, hvw]
  simp

/-- Radial and orthogonal angular directions remain round-orthogonal. -/
theorem tubeFiberDerivative_radial_orthogonal (K : Representative) (s : Circle) (v w : E2)
    (hvw : ⟪v, w⟫_ℝ = 0) :
    ⟪tubeFiberDerivative K s v v, tubeFiberDerivative K s v w⟫_ℝ = 0 := by
  rw [tubeFiberDerivative_inner, hvw]
  simp

end KnotHolonomy.Dots.Development.SphereIntegration
