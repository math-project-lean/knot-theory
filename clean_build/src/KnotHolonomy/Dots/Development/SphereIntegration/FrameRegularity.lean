import KnotHolonomy.Dots.Development.SphereIntegration.CoordinateFrame
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! The previously constructed frame is a genuinely smooth tangent section.
It is identified with native vector-field pullback through the actual global
coordinate map, whose manifold derivative is proved invertible. Thus no
ordinary continuity of arbitrary model-tangent representatives is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold Bundle
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- A constant coordinate vector is converted explicitly to the tangent space
of the actual normed coordinate source. -/
def sourceConstantVectorField (u : R3) (x : R3) : TangentSpace 𝓘(ℝ, R3) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u

theorem sourceConstantVectorField_contMDiff (u : R3) :
    ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞
      (fun x => (⟨x, sourceConstantVectorField u x⟩ : TangentBundle 𝓘(ℝ, R3) R3)) := by
  apply contMDiff_vectorSpace_iff_contDiff.mpr
  change ContDiff ℝ ∞ (fun _ : R3 => u)
  exact contDiff_const

/-- Invertibility of the actual manifold derivative follows from the proved
coordinate differential equivalence and the genuine target tangent conversion. -/
theorem complementCoordinates_mfderiv_isInvertible (K : Representative) (z₀ : Circle)
    (p : Complement K) :
    (mfderiv (𝓡 3) 𝓘(ℝ, R3) (complementCoordinates K z₀) p).IsInvertible := by
  have h : (mvfderiv (𝓡 3) (complementCoordinates K z₀) p).IsInvertible :=
    ⟨complementCoordinateDerivativeEquiv K z₀ p, rfl⟩
  simpa only [mvfderiv, ContinuousLinearMap.isInvertible_equiv_comp] using h

/-- The actual coordinate frame is exactly the native vector-field pullback. -/
theorem complementCoordinateFrame_eq_mpullback (K : Representative) (z₀ : Circle)
    (p : Complement K) (u : R3) :
    VectorField.mpullback (𝓡 3) 𝓘(ℝ, R3) (complementCoordinates K z₀)
      (sourceConstantVectorField u) p = complementCoordinateFrame K z₀ p u := by
  apply (complementCoordinates_mfderiv_isInvertible K z₀ p).inverse_apply_eq.mpr
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (complementCoordinates K z₀ p)).injective
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (complementCoordinates K z₀ p))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (complementCoordinates K z₀ p)).symm u) =
    mvfderiv (𝓡 3) (complementCoordinates K z₀) p (complementCoordinateFrame K z₀ p u)
  rw [ContinuousLinearEquiv.apply_symm_apply, complementCoordinateFrame_velocity]

/-- Genuine tangent-bundle smoothness of the coordinate frame. -/
theorem complementCoordinateFrame_contMDiff (K : Representative) (z₀ : Circle) (u : R3) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Complement K => (⟨p, complementCoordinateFrame K z₀ p u⟩ :
        TangentBundle (𝓡 3) (Complement K))) := by
  have h := (sourceConstantVectorField_contMDiff u).mpullback_vectorField
    (complementCoordinates_contMDiff K z₀) (complementCoordinates_mfderiv_isInvertible K z₀)
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  simpa only [complementCoordinateFrame_eq_mpullback] using h

/-- The inverse length factor is a genuine smooth scalar on the complement. -/
theorem complementFrameScale_inv_contMDiff (K : Representative) (z₀ : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : Complement K => (complementFrameScale K z₀ p)⁻¹) := by
  have hc : ContDiff ℝ ∞ (fun x : R3 => (OrientedSphereChart.squaredRadius x + 4) / 4) := by
    unfold OrientedSphereChart.squaredRadius
    fun_prop
  simpa only [Function.comp_def, complementFrameScale, inv_div] using
    hc.contMDiff.comp (complementCoordinates_contMDiff K z₀)

/-- The spanning round-orthonormal frame consists of actual smooth tangent
sections, proved in the native tangent bundle. -/
theorem complementRoundFrame_contMDiff (K : Representative) (z₀ : Circle) (u : R3) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Complement K => (⟨p, complementRoundFrame K z₀ p u⟩ :
        TangentBundle (𝓡 3) (Complement K))) := by
  exact (complementFrameScale_inv_contMDiff K z₀).smul_section
    (complementCoordinateFrame_contMDiff K z₀ u)

end KnotHolonomy.Dots.Development.SphereIntegration
