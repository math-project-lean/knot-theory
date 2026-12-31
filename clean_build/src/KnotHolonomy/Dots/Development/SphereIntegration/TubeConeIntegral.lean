import KnotHolonomy.Dots.Development.SphereIntegration.TubeConeImage
import Mathlib.MeasureTheory.Function.Jacobian

/-! Genuine Euclidean change of variables for the actual radial tube cone.
The derivative, injectivity and target-volume conversion are all explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubularNeighborhood

/-- Exact nonnegative change of variables on the actual cone image. No
integrability or desired tube-density equality is assumed. -/
theorem lintegral_tubeCone_image (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (f : E4 → ENNReal) (hf : Measurable f) :
    (∫⁻ z in tubeCone K '' tubeConeSlab R, f z) =
      ∫⁻ y in tubeConeSlab R, ENNReal.ofReal (|y 0| ^ 3) *
        ENNReal.ofReal (tubeCartesianJacobian K (Circle.exp (y 1), tubeNormalCoordinates y)) *
          f (tubeCone K y) := by
  have hi : InjOn (tubeConeCoordinates K) (tubeConeSlab R) := by
    intro x hx y hy h
    exact tubeCone_injOn_slab K hR hx hy (ambientCoordinates.injective h)
  have hd : ∀ y ∈ tubeConeSlab R,
      HasFDerivWithinAt (tubeConeCoordinates K) (tubeConeCoordinateDerivative K y) (tubeConeSlab R) y :=
    fun y _ => (tubeConeCoordinates_hasFDerivAt K y).hasFDerivWithinAt
  have hm := measurable_image_of_fderivWithin (tubeConeSlab_measurableSet R) hd hi
  have hp : ambientCoordinates ⁻¹' (tubeConeCoordinates K '' tubeConeSlab R) =
      tubeCone K '' tubeConeSlab R := by
    change ambientCoordinates ⁻¹' ((ambientCoordinates ∘ tubeCone K) '' tubeConeSlab R) = _
    rw [Set.image_comp, Set.preimage_image_eq _ ambientCoordinates.injective]
  have hv := ambientCoordinates_measurePreserving.setLIntegral_comp_preimage hm
    (hf.comp ambientCoordinates.symm.continuous.measurable)
  have hc := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure R4)
    (tubeConeSlab_measurableSet R) hd hi (fun z : R4 => f (ambientCoordinates.symm z))
  calc
    _ = ∫⁻ z in tubeConeCoordinates K '' tubeConeSlab R, f (ambientCoordinates.symm z) := by
      simpa only [hp, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hv
    _ = ∫⁻ y in tubeConeSlab R, ENNReal.ofReal |(tubeConeCoordinateDerivative K y).det| *
        f (ambientCoordinates.symm (tubeConeCoordinates K y)) := hc
    _ = _ := by
      apply setLIntegral_congr_fun (tubeConeSlab_measurableSet R)
      intro y hy
      have he : |(tubeConeCoordinateDerivative K y).det| = |y 0| ^ 3 *
          tubeCartesianJacobian K (Circle.exp (y 1), tubeNormalCoordinates y) := by
        rw [← (tubeConeCoordinates_hasFDerivAt K y).fderiv]
        exact tubeConeCoordinates_abs_fderiv_det K y
      dsimp only
      rw [he, ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) _)]
      simp only [tubeConeCoordinates, ContinuousLinearEquiv.symm_apply_apply]

end KnotHolonomy.Dots.Development.SphereIntegration
