import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrientation
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeConeFrame
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-! Genuine native continuous alternating volume form of the patched cone
metric, with positive ambient outward-first orientation and anchor independence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- The genuine top alternating form of the actual coordinate derivative. -/
def nativeCoordinateVolumeForm (K : Representative) (z₀ : Circle) (p : Complement K) :
    TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ :=
  { (Pi.basisFun ℝ (Fin 3)).det.compLinearMap
      (mvfderiv (𝓡 3) (complementCoordinates K z₀) p).toLinearMap with
    cont := by
      change Continuous (fun v : Fin 3 → TangentSpace (𝓡 3) p =>
        (Pi.basisFun ℝ (Fin 3)).det (fun i => mvfderiv (𝓡 3) (complementCoordinates K z₀) p (v i)))
      simp_rw [Pi.basisFun_det_apply]
      apply Continuous.matrix_det
      exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j).comp
          ((mvfderiv (𝓡 3) (complementCoordinates K z₀) p).continuous.comp (continuous_apply i)) }

theorem nativeCoordinateVolumeForm_apply (K : Representative) (z₀ : Circle) (p : Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    nativeCoordinateVolumeForm K z₀ p v = (nativeFrameCoordinateRows K z₀ p v).det := by
  change (Pi.basisFun ℝ (Fin 3)).det
    (fun i => mvfderiv (𝓡 3) (complementCoordinates K z₀) p (v i)) = _
  rw [Pi.basisFun_det_apply]
  rfl

/-- Coordinate sqrt(det g) times the actual coordinate alternating form. -/
def patchedConeVolumeForm (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ :=
  (chartDensity (complementCoordinates K z₀ p) * patchedConeVolumeRatio K nu z₀ p) •
    nativeCoordinateVolumeForm K z₀ p

/-- The signed ambient expression fixes the actual geometric orientation. -/
theorem patchedConeVolumeForm_ambient (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (v : Fin 3 → TangentSpace (𝓡 3) p) :
    patchedConeVolumeForm K nu z₀ p v =
      patchedConeVolumeRatio K nu z₀ p * (nativeOutwardFirstRows K p v).det := by
  change (chartDensity (complementCoordinates K z₀ p) * patchedConeVolumeRatio K nu z₀ p) *
    nativeCoordinateVolumeForm K z₀ p v = _
  rw [nativeCoordinateVolumeForm_apply, nativeOutwardFirstRows_det K z₀]
  ring

theorem patchedConeVolumeForm_frame (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) :
    patchedConeVolumeForm K nu z₀ p (patchedConeFrame K nu z₀ p) = 1 := by
  rw [patchedConeVolumeForm_ambient, patchedConeFrame_volume_coefficient_one K hnu]

/-- The intrinsic signed volume form is independent of its implementation anchor. -/
theorem patchedConeVolumeForm_anchor_independent (K : Representative) (nu : ℝ)
    (z₀ z₁ : Circle) (p : Complement K) :
    patchedConeVolumeForm K nu z₀ p = patchedConeVolumeForm K nu z₁ p := by
  ext v
  rw [patchedConeVolumeForm_ambient, patchedConeVolumeForm_ambient,
    patchedConeVolumeRatio_anchor_independent K nu z₀ z₁]

theorem patchedConeVolumeForm_coordinates (K : Representative) (nu : ℝ)
    (z₀ : Circle) (p : Complement K) :
    patchedConeVolumeForm K nu z₀ p
      (fun i => complementCoordinateFrame K z₀ p (Pi.single i 1)) =
        Real.sqrt (patchedConeCoordinateGram K nu z₀ p).det := by
  rw [patchedConeVolumeForm_ambient, nativeCoordinateFrame_outward_det,
    patchedConeCoordinateGram_sqrt_det]
  ring

/-- Exact volume normalization of the independently proved positive tube frame. -/
theorem patchedConeVolumeForm_tubeFrame (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    patchedConeVolumeForm K nu z₀ (nativeTubeParam K x) (nativeTubeConeFrame K nu x) = 1 := by
  rw [patchedConeVolumeForm_ambient, nativeTubeConeFrame_volume_coefficient_one K hnu z₀ x hx]

end KnotHolonomy.Dots.Development.SphereIntegration
