import KnotHolonomy.Dots.Development.SphereIntegration.FrameRegularity
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! Commutation of the actual coordinate vector fields, proved by the genuine
vector-field pullback theorem. No chart jet or connection formula is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Constant fields in the genuine normed coordinate tangent bundle commute. -/
theorem sourceConstantVectorField_mlieBracket (u v : R3) :
    VectorField.mlieBracket 𝓘(ℝ, R3) (sourceConstantVectorField u) (sourceConstantVectorField v) = 0 := by
  change VectorField.mlieBracketWithin 𝓘(ℝ, R3) (sourceConstantVectorField u)
    (sourceConstantVectorField v) univ = 0
  rw [VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ]
  change VectorField.lieBracket ℝ (fun _ : R3 => u) (fun _ : R3 => v) = 0
  funext x
  simp [VectorField.lieBracket]

/-- Actual native coordinate-frame brackets vanish on the original complement. -/
theorem complementCoordinateFrame_mlieBracket (K : Representative) (z₀ : Circle)
    (u v : R3) (p : Complement K) :
    VectorField.mlieBracket (𝓡 3) (fun q => complementCoordinateFrame K z₀ q u)
      (fun q => complementCoordinateFrame K z₀ q v) p = 0 := by
  have h := VectorField.mpullback_mlieBracket
    ((sourceConstantVectorField_contMDiff u).mdifferentiable (by simp) (complementCoordinates K z₀ p))
    ((sourceConstantVectorField_contMDiff v).mdifferentiable (by simp) (complementCoordinates K z₀ p))
    (complementCoordinates_contMDiff K z₀ p) (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
  have hf (w : R3) : VectorField.mpullback (𝓡 3) 𝓘(ℝ, R3) (complementCoordinates K z₀)
      (sourceConstantVectorField w) = fun q => complementCoordinateFrame K z₀ q w :=
    funext (fun q => complementCoordinateFrame_eq_mpullback K z₀ q w)
  rw [sourceConstantVectorField_mlieBracket, VectorField.mpullback_zero, hf u, hf v] at h
  exact h.symm

end KnotHolonomy.Dots.Development.ChernSimonsFunctional
