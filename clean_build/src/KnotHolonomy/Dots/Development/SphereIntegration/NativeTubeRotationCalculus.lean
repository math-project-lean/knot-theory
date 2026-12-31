import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeNormalCalculus

/-! Actual scalar polar rotation entries and their checked manifold derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- The two actual real coefficients z_j/r, without choosing an angular branch. -/
def nativeTubeRotation (K : Representative) (j : Fin 2) (x : nativeTubeSourceOpen K) : ℝ :=
  nativeTubeRadialCoordinates K x j

theorem nativeTubeRotation_contMDiff (K : Representative) (j : Fin 2) :
    ContMDiff sourceModel 𝓘(ℝ, ℝ) ∞ (nativeTubeRotation K j) :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : E2 →L[ℝ] ℝ).contMDiff.comp
    (nativeTubeRadialCoordinates_contMDiff K)

theorem nativeTubeRotation_mvfderiv (K : Representative) (j : Fin 2)
    (x : nativeTubeSourceOpen K) (u : TangentSpace sourceModel x) :
    mvfderiv sourceModel (nativeTubeRotation K j) x u =
      mvfderiv sourceModel (nativeTubeRadialCoordinates K) x u j := by
  change mvfderiv sourceModel
    (fun y => (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j : E2 →L[ℝ] ℝ) (nativeTubeRadialCoordinates K y)) x u = _
  rw [clm_mvfderiv_comp sourceModel _
    ((nativeTubeRadialCoordinates_contMDiff K).mdifferentiable (by simp) x)]
  rfl

/-- The positive normal rotation has determinant one. -/
theorem nativeTubeRotation_sq (K : Representative) (x : nativeTubeSourceOpen K) :
    nativeTubeRotation K 0 x ^ 2 + nativeTubeRotation K 1 x ^ 2 = 1 := by
  have h := congrArg (fun t : ℝ => t ^ 2) (NormalCone.radialUnit_norm x.property.2)
  simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, nativeTubeRotation,
    nativeTubeRadialCoordinates] using h

theorem nativeTubeRotation_longitude (K : Representative) (j : Fin 2) (x : nativeTubeSourceOpen K) :
    mvfderiv sourceModel (nativeTubeRotation K j) x (nativeTubeSourceConeFrame K 1 x 0) = 0 := by
  rw [nativeTubeRotation_mvfderiv, nativeTubeRadialCoordinates_longitude]
  rfl

theorem nativeTubeRotation_radial (K : Representative) (j : Fin 2) (x : nativeTubeSourceOpen K) :
    mvfderiv sourceModel (nativeTubeRotation K j) x (nativeTubeSourceConeFrame K 1 x 1) = 0 := by
  rw [nativeTubeRotation_mvfderiv, nativeTubeRadialCoordinates_radial]
  rfl

/-- Exact ordinary angular derivatives of both entries, including their signs and 1/r factor. -/
theorem nativeTubeRotation_angular (K : Representative) (j : Fin 2) (x : nativeTubeSourceOpen K) :
    mvfderiv sourceModel (nativeTubeRotation K j) x (nativeTubeSourceConeFrame K 1 x 2) =
      ‖x.1.2‖⁻¹ * ![-nativeTubeRotation K 1 x, nativeTubeRotation K 0 x] j := by
  rw [nativeTubeRotation_mvfderiv, nativeTubeRadialCoordinates_angular]
  change ‖x.1.2‖⁻¹ * NormalCone.angularUnit x.1.2 j = _
  congr 1
  fin_cases j <;>
    simp [NormalCone.angularUnit, NormalCone.quarterTurn, nativeTubeRotation,
      nativeTubeRadialCoordinates, NormalCone.radialUnit]

end KnotHolonomy.Dots.Development.SphereIntegration
