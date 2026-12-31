import KnotHolonomy.Dots.Development.SphereIntegration.CoordinateFrame
import KnotHolonomy.Dots.Development.SphereIntegration.FrameContraction

/-! Actual round-frame change maps act isometrically on the explicitly
separate Euclidean source. No inner-product instance is imposed on the
manifold's existing model tangent norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting

/-- The actual round frame as an algebraic equivalence from the explicit
Euclidean source; its target retains its original model-space norm. -/
def complementEuclideanRoundFrame (K : Representative) (z₀ : Circle) (p : Complement K) :
    E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  SphereChart.euclideanCoordinates.symm.toLinearEquiv.trans
    ((LinearEquiv.smulOfNeZero ℝ R3 (complementFrameScale K z₀ p)⁻¹
      (inv_ne_zero (complementFrameScale_pos K z₀ p).ne')).trans
        (complementCoordinateDerivativeEquiv K z₀ p).symm.toLinearEquiv)

@[simp] theorem complementEuclideanRoundFrame_apply (K : Representative) (z₀ : Circle)
    (p : Complement K) (u : E3) :
    complementEuclideanRoundFrame K z₀ p u =
      complementRoundFrame K z₀ p (SphereChart.euclideanCoordinates.symm u) := by
  simp only [complementEuclideanRoundFrame, LinearEquiv.trans_apply,
    LinearEquiv.smulOfNeZero_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    map_smul, complementRoundFrame, smul_apply, complementCoordinateFrame,
    ContinuousLinearEquiv.coe_coe]

theorem complementEuclideanRoundFrame_inner (K : Representative) (z₀ : Circle)
    (p : Complement K) (u v : E3) :
    complementRoundInner K p (complementEuclideanRoundFrame K z₀ p u)
      (complementEuclideanRoundFrame K z₀ p v) = ⟪u, v⟫_ℝ := by
  simp only [complementEuclideanRoundFrame_apply, complementRoundFrame_inner,
    sourceEuclideanCoordinates_pairing]

/-- The transition between two actual round frames, expressed on Euclidean
sources, is a genuine linear isometry. -/
def complementRoundFrameTransition (K : Representative) (z₀ z₁ : Circle) (p : Complement K) :
    E3 ≃ₗᵢ[ℝ] E3 :=
  ((complementEuclideanRoundFrame K z₁ p).trans
    (complementEuclideanRoundFrame K z₀ p).symm).isometryOfInner (by
      intro u v
      rw [← complementEuclideanRoundFrame_inner K z₀ p]
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      exact complementEuclideanRoundFrame_inner K z₁ p u v)

@[simp] theorem complementRoundFrameTransition_apply (K : Representative) (z₀ z₁ : Circle)
    (p : Complement K) (u : E3) :
    complementEuclideanRoundFrame K z₀ p (complementRoundFrameTransition K z₀ z₁ p u) =
      complementEuclideanRoundFrame K z₁ p u :=
  (complementEuclideanRoundFrame K z₀ p).apply_symm_apply _

/-- The ordinary Euclidean orthonormal basis, explicit at the source. -/
def roundSourceBasis : OrthonormalBasis (Fin 3) ℝ E3 :=
  OrthonormalBasis.ofRepr (LinearIsometryEquiv.refl ℝ E3)

@[simp] theorem roundSourceBasis_coordinates (i : Fin 3) :
    SphereChart.euclideanCoordinates.symm (roundSourceBasis i) = Pi.single i 1 := by
  simp only [roundSourceBasis, OrthonormalBasis.coe_ofRepr, SphereChart.euclideanCoordinates,
    ContinuousLinearEquiv.symm_symm, LinearIsometryEquiv.symm, LinearIsometryEquiv.refl]
  exact PiLp.ofLp_single (β := fun _ : Fin 3 => ℝ) 2 i (1 : ℝ)

@[simp] theorem complementEuclideanRoundFrame_basis (K : Representative) (z₀ : Circle)
    (p : Complement K) (i : Fin 3) :
    complementEuclideanRoundFrame K z₀ p (roundSourceBasis i) =
      complementRoundFrame K z₀ p (Pi.single i 1) := by
  rw [complementEuclideanRoundFrame_apply, roundSourceBasis_coordinates]

end KnotHolonomy.Dots.Development.SphereIntegration
