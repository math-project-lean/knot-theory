import KnotHolonomy.Dots.Development.SphereIntegration.TubeJacobianAlgebra

/-! The signed actual ambient tube-frame determinant. Full longitudinal
frame variation is retained; no native measure identification is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Metric Module
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotNormalOrientation KnotHolonomy.Family.KnotTubeMap

/-- Outward position, arbitrary longitudinal vector, and the two genuine
normal-fiber derivatives, in that fixed order. -/
def tubeOrientedVectors (K : Representative) (s : Circle) (v : E2) (W : E4) : Fin 4 → E4 :=
  ![ambientTube K (s, v), W,
    tubeFiberDerivative K s v (EuclideanSpace.single 0 1),
    tubeFiberDerivative K s v (EuclideanSpace.single 1 1)]

/-- Literal coordinates of the actual derivative frame in the actual +1 knot
frame. Nonlongitudinal components of W remain explicit at this stage. -/
theorem tubeOrientedVectors_coordinates (K : Representative) (s : Circle) (v : E2) (W : E4) :
    tubeFrameCoordinates K s (tubeOrientedVectors K s v W) =
      Matrix.of ![![scale v, 0, scale v * v 0, scale v * v 1],
        ![⟪ambientPosition K s, W⟫_ℝ, ⟪unitTangent K s, W⟫_ℝ,
          ⟪unitNormal K s, W⟫_ℝ, ⟪secondNormal K s, W⟫_ℝ],
        ![-scale v ^ 3 * v 0, 0, scale v - scale v ^ 3 * (v 0) ^ 2,
          -scale v ^ 3 * v 0 * v 1],
        ![-scale v ^ 3 * v 1, 0, -scale v ^ 3 * v 1 * v 0,
          scale v - scale v ^ 3 * (v 1) ^ 2]] := by
  have hn1 : ⟪unitNormal K s, unitTangent K s⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_unitTangent_firstNormal]
  have hn2 : ⟪secondNormal K s, unitTangent K s⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_unitTangent_secondNormal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tubeFrameCoordinates, tubeOrientedVectors, OrthonormalBasis.repr_apply_apply,
      frameBasis_apply, fourFrame, ambientTube, tubeFiberDerivative_apply,
      normalDirections_apply, EuclideanSpace.inner_single_right,
      unitNormal_norm, unitNormal_inner_position, hn1, hn2, real_inner_comm]
  all_goals ring

/-- The signed determinant is lambda^3 times the actual longitudinal unit-
tangent component. Every radial/normal component of W cancels algebraically. -/
theorem tubeOrientedVectors_det (K : Representative) (s : Circle) (v : E2) (W : E4) :
    (tubeAmbientRows (tubeOrientedVectors K s v W)).det =
      scale v ^ 3 * ⟪unitTangent K s, W⟫_ℝ := by
  rw [tubeAmbientRows_det K s, tubeOrientedVectors_coordinates, tubeJacobianMatrix_det]

end KnotHolonomy.Dots.Development.SphereIntegration
