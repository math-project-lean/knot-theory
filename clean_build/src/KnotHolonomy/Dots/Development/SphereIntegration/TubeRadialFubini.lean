import KnotHolonomy.Dots.Development.SphereIntegration.TubeSphereRadialIntegral
import KnotHolonomy.Dots.Development.SphereIntegration.RadialFubini

/-! Exact radius-first Tonelli factorization for the actual tube cone,
including the complete half-open angular fundamental interval. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotNormalTwoFrame

/-- Literal Cartesian normal coordinates in the three-variable base. -/
def tubeBaseNormalCoordinates : R3 →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 2 => ContinuousLinearMap.proj i.succ))

@[simp] theorem tubeBaseNormalCoordinates_apply (x : R3) (i : Fin 2) :
    tubeBaseNormalCoordinates x i = x i.succ := rfl

@[simp] theorem tubeBaseNormalCoordinates_angularPart (y : R4) :
    tubeBaseNormalCoordinates (angularPart y) = tubeNormalCoordinates y := by
  ext i
  rfl

def tubeCartesianBase (R : ℝ) : Set R3 :=
  {x | x 0 ∈ Ioc (-Real.pi) Real.pi ∧ ‖tubeBaseNormalCoordinates x‖ < R}

theorem tubeCartesianBase_measurableSet (R : ℝ) : MeasurableSet (tubeCartesianBase R) :=
  ((ContinuousLinearMap.proj 0 : R3 →L[ℝ] ℝ).continuous.measurable measurableSet_Ioc).inter
    (isOpen_lt tubeBaseNormalCoordinates.continuous.norm continuous_const).measurableSet

theorem tubeConeSlab_eq_base_inter_radial (R : ℝ) :
    tubeConeSlab R = angularPart ⁻¹' tubeCartesianBase R ∩ radialSlab := by
  ext y
  simp only [tubeConeSlab, tubeCartesianBase, radialSlab, mem_ofPred_eq, mem_inter_iff,
    mem_preimage, tubeBaseNormalCoordinates_angularPart, angularPart_apply, radialPart_apply]
  change ((0 < y 0 ∧ y 0 < 1) ∧ y 1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖tubeNormalCoordinates y‖ < R) ↔
    ((y 1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖tubeNormalCoordinates y‖ < R) ∧ 0 < y 0 ∧ y 0 < 1)
  tauto

/-- The radial factor is exactly 1/4. No integrability is assumed for the
remaining nonnegative angular-Cartesian integrand. -/
theorem tubeConeSlab_lintegral_factor (R : ℝ) (G : R3 → ENNReal) (hG : Measurable G) :
    (∫⁻ y in tubeConeSlab R, ENNReal.ofReal (|y 0| ^ 3) * G (angularPart y)) =
      (4 : ENNReal)⁻¹ * ∫⁻ x in tubeCartesianBase R, G x := by
  have hs := tubeCartesianBase_measurableSet R
  have hp := angularPart.continuous.measurable hs
  have h := radialSlab_lintegral_factor ((tubeCartesianBase R).indicator G) (hG.indicator hs)
  have he : (fun y : R4 => ENNReal.ofReal (|radialPart y| ^ 3) *
      (tubeCartesianBase R).indicator G (angularPart y)) =
      (angularPart ⁻¹' tubeCartesianBase R).indicator
        (fun y => ENNReal.ofReal (|y 0| ^ 3) * G (angularPart y)) := by
    funext y
    by_cases hy : angularPart y ∈ tubeCartesianBase R <;> simp [hy]
  rw [he, lintegral_indicator hp, Measure.restrict_restrict hp,
    ← tubeConeSlab_eq_base_inter_radial, lintegral_indicator hs] at h
  exact h

end KnotHolonomy.Dots.Development.SphereIntegration
