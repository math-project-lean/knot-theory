import KnotHolonomy.Dots.Development.SphereIntegration.TubePolarJacobian
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Exact conversion of the two angular coordinate measures to normalized
period-2pi Haar probability. This is coordinate-measure algebra, not yet
identification with the actual native tube volume. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration

/-- The exact angular quotient used by both longitudinal and meridional model factors. -/
abbrev TubeAngle := AddCircle (2 * Real.pi)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The quotient parameter follows the actual positive Circle exponential
with no additional angular rescaling. -/
theorem tubeAngle_homeomorphCircle_mk (t : ℝ) :
    AddCircle.homeomorphCircle' (t : TubeAngle) = Circle.exp t :=
  AddCircle.homeomorphCircle'_apply_mk t

/-- Each unnormalized angular length measure is 2pi times Haar probability. -/
theorem tubeAngle_volume_eq_haar :
    (volume : Measure TubeAngle) = ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle :=
  AddCircle.volume_eq_smul_haarAddCircle

/-- Both angular factors are retained: longitude and meridian each contribute 2pi. -/
theorem tubeAngle_prod_volume_eq_haar :
    (volume : Measure TubeAngle).prod (volume : Measure TubeAngle) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) •
        (AddCircle.haarAddCircle : Measure TubeAngle).prod AddCircle.haarAddCircle := by
  rw [tubeAngle_volume_eq_haar, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  congr 1
  rw [pow_two]
  exact (ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)).symm

/-- The nonnegative integral version is valid before any finiteness claim. -/
theorem tubeAngle_prod_lintegral_eq_haar (f : TubeAngle × TubeAngle → ENNReal) :
    (∫⁻ x, f x ∂(volume : Measure TubeAngle).prod volume) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) *
        ∫⁻ x, f x ∂(AddCircle.haarAddCircle : Measure TubeAngle).prod AddCircle.haarAddCircle := by
  rw [tubeAngle_prod_volume_eq_haar, lintegral_smul_measure]
  rfl

end KnotHolonomy.Dots.Development.SphereIntegration
