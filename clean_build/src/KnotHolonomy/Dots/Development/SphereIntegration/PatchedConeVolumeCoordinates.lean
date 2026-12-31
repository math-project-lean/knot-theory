import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoordinateGram
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementDensityCoordinates

/-! Genuine sqrt(det g) characterization of the constructed patched-cone
volume in every existing global complement chart. The density is derived
from the actual native metric coordinate Gram matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Literal square-root determinant of the actual native metric in coordinate
vectors, extended by zero only off the actual open coordinate domain. -/
def patchedConeCoordinateVolumeDensity (K : Representative) (nu : ℝ) (z₀ : Circle)
    (x : R3) : ENNReal := by
  classical
  exact if hx : x ∈ complementCoordinateOpen K z₀ then ENNReal.ofReal
    (Real.sqrt (patchedConeCoordinateGram K nu z₀
      ((complementCoordinateDiffeomorph K z₀).symm ⟨x, hx⟩)).det) else 0

/-- The proved native round density and actual metric Gram ratio reproduce
exactly the coordinate sqrt(det g), with no inserted measure certificate. -/
theorem patchedConeCoordinateVolumeDensity_eq (K : Representative) (nu : ℝ) (z₀ : Circle)
    (x : R3) :
    patchedConeCoordinateVolumeDensity K nu z₀ x = ENNReal.ofReal (chartDensity x) *
      complementCoordinateExtension K z₀ (fun p => ENNReal.ofReal (patchedConeVolumeRatio K nu z₀ p)) x := by
  by_cases hx : x ∈ complementCoordinateOpen K z₀
  · rw [patchedConeCoordinateVolumeDensity, dite_eq_left hx]
    let q : complementCoordinateOpen K z₀ := ⟨x, hx⟩
    change ENNReal.ofReal (Real.sqrt (patchedConeCoordinateGram K nu z₀
      ((complementCoordinateDiffeomorph K z₀).symm q)).det) =
      ENNReal.ofReal (chartDensity x) * complementCoordinateExtension K z₀ _ q
    rw [complementCoordinateExtension_subtype, patchedConeCoordinateGram_sqrt_det,
      complementCoordinates_parametrization, ENNReal.ofReal_mul (chartDensity_pos (q : R3)).le]
  · rw [patchedConeCoordinateVolumeDensity, dite_eq_right hx,
      complementCoordinateExtension_zero K z₀ _ hx, mul_zero]

theorem patchedConeCoordinateVolumeDensity_measurable (K : Representative) (nu : ℝ)
    (z₀ : Circle) : Measurable (patchedConeCoordinateVolumeDensity K nu z₀) := by
  have he : patchedConeCoordinateVolumeDensity K nu z₀ = fun x => ENNReal.ofReal (chartDensity x) *
      complementCoordinateExtension K z₀ (fun p => ENNReal.ofReal (patchedConeVolumeRatio K nu z₀ p)) x :=
    funext (patchedConeCoordinateVolumeDensity_eq K nu z₀)
  rw [he]
  exact chartDensity_continuous.measurable.ennreal_ofReal.mul
    (complementCoordinateExtension_measurable K z₀ _
      (patchedConeVolumeRatio_continuous K nu z₀).measurable.ennreal_ofReal)

/-- Actual global-coordinate characterization of the patched native metric's
volume: its pushforward is precisely Lebesgue measure times sqrt(det g). -/
theorem patchedConeMeasure_map_coordinates (K : Representative) (nu : ℝ) (z₀ : Circle) :
    Measure.map (complementCoordinates K z₀) (patchedConeMeasure K nu) =
      (volume : Measure R3).withDensity (patchedConeCoordinateVolumeDensity K nu z₀) := by
  rw [patchedConeMeasure_eq_withDensity K nu z₀,
    complementMeasure_map_withDensity_coordinates K z₀ _
      (patchedConeVolumeRatio_continuous K nu z₀).measurable.ennreal_ofReal]
  apply congrArg (fun w : R3 → ENNReal => (volume : Measure R3).withDensity w)
  funext x
  exact (patchedConeCoordinateVolumeDensity_eq K nu z₀ x).symm

end KnotHolonomy.Dots.Development.SphereIntegration
