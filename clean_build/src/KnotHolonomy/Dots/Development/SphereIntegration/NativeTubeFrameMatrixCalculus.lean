import KnotHolonomy.Dots.Development.SphereIntegration.NativeDensityDeterminant
import KnotHolonomy.Dots.Development.SphereIntegration.FrameBracketTraceAlgebra
import KnotHolonomy.Dots.Development.SphereIntegration.NativeCoordinateBracket

/-! Actual native moving-frame matrix derivatives and their genuine bracket matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold Filter Topology
open scoped Manifold ContDiff Matrix
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

def nativeTubeFrameMatrix (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (nativeTubeFrameCoordinates K nu z₀ p)

def nativeTubeFrameMatrixDerivative (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (mvfderiv (𝓡 3) (nativeTubeFrameCoordinates K nu z₀) p
    (complementCoordinateFrame K z₀ p (Pi.single i 1)))

theorem nativeTubeFrameCoordinates_matrix_contMDiffAt (K : Representative) (nu : ℝ)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ (nativeTubeFrameCoordinates K nu z₀) p := by
  apply contMDiffAt_pi_space.mpr
  intro j
  apply contMDiffAt_pi_space.mpr
  intro i
  exact nativeTubeFrameCoordinates_contMDiffAt K nu z₀ hp j i

/-- Matrix entry differentiation is exactly the actual scalar native derivative. -/
theorem native_mvfderiv_matrix_entry (K : Representative) (C : Complement K → Fin 3 → Fin 3 → ℝ)
    (p : Complement K) (hC : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) C p)
    (u : TangentSpace (𝓡 3) p) (j k : Fin 3) :
    mvfderiv (𝓡 3) (fun q => C q j k) p u = mvfderiv (𝓡 3) C p u j k := by
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj j : (Fin 3 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
  change mvfderiv (𝓡 3) (L ∘ C) p u = L (mvfderiv (𝓡 3) C p u)
  rw [mvfderiv_comp p L.differentiableAt.mdifferentiableAt hC, mvfderiv_eq_fderiv, L.fderiv]
  rfl

theorem nativeTubeFrameMatrixDerivative_entry (K : Representative) (nu : ℝ) (z₀ : Circle)
    {p : Complement K} (hp : p ∈ puncturedTube K) (i j k : Fin 3) :
    nativeTubeFrameMatrixDerivative K nu z₀ p i j k =
      mvfderiv (𝓡 3) (fun q => nativeTubeFrameCoordinates K nu z₀ q j k) p
        (complementCoordinateFrame K z₀ p (Pi.single i 1)) :=
  (native_mvfderiv_matrix_entry K _ p
    ((nativeTubeFrameCoordinates_matrix_contMDiffAt K nu z₀ hp).mdifferentiableAt (by simp)) _ j k).symm

/-- Actual coordinate Lie brackets agree with the finite derivative matrix formula. -/
theorem nativeTubeFrame_bracket_matrix (K : Representative) (nu : ℝ) (z₀ : Circle)
    {p : Complement K} (hp : p ∈ puncturedTube K) (j k l : Fin 3) :
    frameBracketMatrix (nativeTubeFrameMatrix K nu z₀ p) (nativeTubeFrameMatrixDerivative K nu z₀ p) j k l =
      nativeCoordinateCovector K z₀ p l
        (VectorField.mlieBracket (𝓡 3) (nativeTubeConeVectorField K nu j) (nativeTubeConeVectorField K nu k) p) := by
  rw [frameBracketMatrix_apply]
  simp only [nativeTubeFrameMatrixDerivative_entry K nu z₀ hp]
  have h := nativeCoordinateBracket_formula K z₀ (nativeTubeConeVectorField K nu j)
    (nativeTubeConeVectorField K nu k) p
    (nativeTubeConeVectorField_contMDiffAt K nu hp j) (nativeTubeConeVectorField_contMDiffAt K nu hp k) l
  rw [Finset.sum_sub_distrib] at h
  exact h.symm

end KnotHolonomy.Dots.Development.SphereIntegration
