import KnotHolonomy.Dots.Development.SphereIntegration.RadialMeasure
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual radial coordinates built from the supplied positive-orientation
sphere parametrization. Source coordinate functions and Euclidean ambient
coordinates are related by explicit continuous linear/measure equivalences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Geometry

abbrev R3 := Fin 3 → ℝ
abbrev R4 := Fin 4 → ℝ

/-- Explicit actual L2-to-coordinate-max-norm conversion in ambient dimension four. -/
def ambientCoordinates : E4 ≃L[ℝ] R4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

/-- The same literal map preserves the actual volume measures; this is not a norm identity. -/
theorem ambientCoordinates_measurePreserving : MeasurePreserving ambientCoordinates :=
  PiLp.volume_preserving_ofLp (Fin 4)

/-- The first actual radial coordinate. -/
def radialPart : R4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- The remaining three literal coordinates, in their unchanged order. -/
def angularPart : R4 →L[ℝ] R3 :=
  ContinuousLinearMap.pi (fun i : Fin 3 => ContinuousLinearMap.proj i.succ)

@[simp] theorem radialPart_apply (y : R4) : radialPart y = y 0 := rfl
@[simp] theorem angularPart_apply (y : R4) (i : Fin 3) : angularPart y i = y i.succ := rfl

/-- The literal radial extension of the actual orientation-controlled sphere map. -/
def radialCone (y : R4) : E4 := radialPart y • OrientedSphereChart.ambientMap (angularPart y)

/-- Its target converted explicitly to ordinary four-coordinate functions. -/
def radialConeCoordinates (y : R4) : R4 := ambientCoordinates (radialCone y)

/-- The derivative contains the actual radial position and sphere derivative. -/
def radialConeDerivative (y : R4) : R4 →L[ℝ] E4 :=
  radialPart y • ((fderiv ℝ OrientedSphereChart.ambientMap (angularPart y)).comp angularPart) +
    radialPart.smulRight (OrientedSphereChart.ambientMap (angularPart y))

theorem radialCone_hasFDerivAt (y : R4) : HasFDerivAt radialCone (radialConeDerivative y) y := by
  exact radialPart.hasFDerivAt.smul
    ((OrientedSphereChart.ambientMap_contDiff.differentiable (by simp) (angularPart y)).hasFDerivAt.comp y
      angularPart.hasFDerivAt)

/-- Genuine source differentiability, including points where the radius is zero. -/
theorem radialCone_contDiff : ContDiff ℝ ∞ radialCone :=
  radialPart.contDiff.smul (OrientedSphereChart.ambientMap_contDiff.comp angularPart.contDiff)

/-- The radial coordinate is recovered by the actual Euclidean ambient norm. -/
theorem radialCone_norm (y : R4) : ‖radialCone y‖ = |radialPart y| := by
  have hn : ‖OrientedSphereChart.ambientMap (angularPart y)‖ = 1 := by
    simpa only [OrientedSphereChart.ambientMap, Metric.mem_sphere, dist_zero_right] using
      (OrientedSphereChart.embedding (angularPart y)).property
  rw [radialCone, norm_smul, hn, mul_one, Real.norm_eq_abs]

/-- On positive radii, radial normalization recovers exactly the supplied sphere map. -/
theorem radialDirection_radialCone (y : R4) (hy : 0 < radialPart y) :
    radialDirection (radialCone y) = OrientedSphereChart.chartMap (angularPart y) := by
  have hn : ‖radialCone y‖ = radialPart y := by rw [radialCone_norm, abs_of_pos hy]
  have hz : radialCone y ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact ne_of_gt hy)
  apply Subtype.ext
  rw [radialDirection_coe_of_ne_zero hz, hn, radialCone, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hy), one_smul]
  rfl

/-- Distinct positive radial-coordinate pairs have distinct actual ambient images. -/
theorem radialCone_injOn_positive : InjOn radialCone {y : R4 | 0 < radialPart y} := by
  intro x hx y hy he
  change 0 < radialPart x at hx
  change 0 < radialPart y at hy
  have hr : radialPart x = radialPart y := by
    have h := congrArg norm he
    simpa only [radialCone_norm, abs_of_pos hx, abs_of_pos hy] using h
  have hs := congrArg radialDirection he
  rw [radialDirection_radialCone x hx, radialDirection_radialCone y hy] at hs
  have ha := OrientedSphereChart.chartMap_injective hs
  funext i
  exact Fin.cases hr (fun j => congrFun ha j) i

end KnotHolonomy.Dots.Development.SphereIntegration
