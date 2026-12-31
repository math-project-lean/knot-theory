import KnotHolonomy.Dots.Development.SphereIntegration.ComplementMetric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Genuine coordinate and round-orthonormal frames on the actual complement.
The frame is obtained by inverting the proved injective actual coordinate
derivative in dimension three, then applying the proved conformal scaling.
It is not a constant frame on the manifold's model tangent coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

theorem complementCoordinateDerivative_injective (K : Representative) (z₀ : Circle)
    (p : Complement K) : Injective (mvfderiv (𝓡 3) (complementCoordinates K z₀) p) := by
  intro u v huv
  apply complementAmbientTangent_injective K p
  rw [complementAmbientTangent_coordinates K z₀, complementAmbientTangent_coordinates K z₀, huv]

/-- The actual global coordinate derivative, bundled with its proved inverse.
Finite dimensionality supplies continuity of the inverse, not its existence. -/
def complementCoordinateDerivativeEquiv (K : Representative) (z₀ : Circle) (p : Complement K) :
    TangentSpace (𝓡 3) p ≃L[ℝ] R3 :=
  (LinearMap.linearEquivOfInjective
    (mvfderiv (𝓡 3) (complementCoordinates K z₀) p).toLinearMap
    (complementCoordinateDerivative_injective K z₀ p)
    (by change finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (Fin 3 → ℝ); simp))
      |>.toContinuousLinearEquiv

@[simp] theorem complementCoordinateDerivativeEquiv_apply (K : Representative) (z₀ : Circle)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    complementCoordinateDerivativeEquiv K z₀ p u =
      mvfderiv (𝓡 3) (complementCoordinates K z₀) p u := rfl

/-- Actual tangent vectors corresponding to arbitrary coordinate directions. -/
def complementCoordinateFrame (K : Representative) (z₀ : Circle) (p : Complement K) :
    R3 →L[ℝ] TangentSpace (𝓡 3) p :=
  (complementCoordinateDerivativeEquiv K z₀ p).symm.toContinuousLinearMap

theorem complementCoordinateFrame_velocity (K : Representative) (z₀ : Circle)
    (p : Complement K) (u : R3) :
    mvfderiv (𝓡 3) (complementCoordinates K z₀) p (complementCoordinateFrame K z₀ p u) = u :=
  (complementCoordinateDerivativeEquiv K z₀ p).apply_symm_apply u

theorem complementRoundInner_coordinateFrame (K : Representative) (z₀ : Circle)
    (p : Complement K) (u v : R3) :
    complementRoundInner K p (complementCoordinateFrame K z₀ p u)
      (complementCoordinateFrame K z₀ p v) =
      (4 / (OrientedSphereChart.squaredRadius (complementCoordinates K z₀ p) + 4)) ^ 2 *
        ∑ i : Fin 3, u i * v i := by
  rw [complementRoundInner_coordinates K z₀]
  simp only [complementCoordinateFrame_velocity]

/-- The actual positive local length scaling, evaluated at genuine coordinates. -/
def complementFrameScale (K : Representative) (z₀ : Circle) (p : Complement K) : ℝ :=
  4 / (OrientedSphereChart.squaredRadius (complementCoordinates K z₀ p) + 4)

theorem complementFrameScale_pos (K : Representative) (z₀ : Circle) (p : Complement K) :
    0 < complementFrameScale K z₀ p :=
  div_pos (by norm_num) (OrientedSphereChart.denominator_pos _)

/-- The actual tangent frame normalized for the proved round pairing. -/
def complementRoundFrame (K : Representative) (z₀ : Circle) (p : Complement K) :
    R3 →L[ℝ] TangentSpace (𝓡 3) p :=
  (complementFrameScale K z₀ p)⁻¹ • complementCoordinateFrame K z₀ p

theorem complementRoundFrame_inner (K : Representative) (z₀ : Circle)
    (p : Complement K) (u v : R3) :
    complementRoundInner K p (complementRoundFrame K z₀ p u)
      (complementRoundFrame K z₀ p v) = ∑ i : Fin 3, u i * v i := by
  have hn := (complementFrameScale_pos K z₀ p).ne'
  change ⟪complementAmbientTangent K p ((complementFrameScale K z₀ p)⁻¹ •
      complementCoordinateFrame K z₀ p u),
    complementAmbientTangent K p ((complementFrameScale K z₀ p)⁻¹ •
      complementCoordinateFrame K z₀ p v)⟫_ℝ = _
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
  change (complementFrameScale K z₀ p)⁻¹ * ((complementFrameScale K z₀ p)⁻¹ *
    complementRoundInner K p (complementCoordinateFrame K z₀ p u)
      (complementCoordinateFrame K z₀ p v)) = _
  rw [complementRoundInner_coordinateFrame]
  change (complementFrameScale K z₀ p)⁻¹ * ((complementFrameScale K z₀ p)⁻¹ *
    ((complementFrameScale K z₀ p) ^ 2 * ∑ i : Fin 3, u i * v i)) = _
  field_simp

theorem complementRoundFrame_surjective (K : Representative) (z₀ : Circle)
    (p : Complement K) : Surjective (complementRoundFrame K z₀ p) := by
  intro u
  refine ⟨complementFrameScale K z₀ p • complementCoordinateDerivativeEquiv K z₀ p u, ?_⟩
  simp only [complementRoundFrame, smul_apply, complementCoordinateFrame, map_smul,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
    mul_inv_cancel₀ (complementFrameScale_pos K z₀ p).ne', one_smul]

/-- The three literal coordinate directions become an actual orthonormal round
frame. Its tangent values depend on the genuine coordinate differential. -/
theorem complementRoundFrame_basis_inner (K : Representative) (z₀ : Circle)
    (p : Complement K) (i j : Fin 3) :
    complementRoundInner K p (complementRoundFrame K z₀ p (Pi.single i 1))
      (complementRoundFrame K z₀ p (Pi.single j 1)) = if i = j then 1 else 0 := by
  rw [complementRoundFrame_inner]
  simp [Pi.single_apply, eq_comm]

end KnotHolonomy.Dots.Development.SphereIntegration
