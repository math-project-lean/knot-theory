import KnotHolonomy.Dots.Development.SphereIntegration.ComplementIntegral
import KnotHolonomy.Dots.Development.SphereIntegration.RotatedOrientation

/-! Newly reconstructed fixed-anchor top-degree coefficient integration.
The outward-first chart sign is independently proved by the actual derivative
frame determinant. This file does not infer anchor invariance from measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function MeasureTheory
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact density conversion in the positively outward-oriented chart. -/
def orientedCoefficient {K : Representative} (z₀ : Circle) (f : Complement K → V)
    (p : Complement K) : V :=
  (chartDensity (complementCoordinates K z₀ p))⁻¹ • f p

theorem orientedCoefficient_continuous {K : Representative} (z₀ : Circle)
    {f : Complement K → V} (hf : Continuous f) : Continuous (orientedCoefficient z₀ f) :=
  ((chartDensity_continuous.comp (complementCoordinates_contMDiff K z₀).continuous).inv₀
    (fun _ => (chartDensity_pos _).ne')).smul hf

theorem orientedCoefficient_hasCompactSupport {K : Representative} (z₀ : Circle)
    {f : Complement K → V} (hs : HasCompactSupport f) :
    HasCompactSupport (orientedCoefficient z₀ f) := hs.smul_left

theorem orientedCoefficient_integrable {K : Representative} (z₀ : Circle)
    {f : Complement K → V} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (orientedCoefficient z₀ f) (complementMeasure K) :=
  complementMeasure_integrable_of_continuous_compactSupport K
    (orientedCoefficient_continuous z₀ hf) (orientedCoefficient_hasCompactSupport z₀ hs)

theorem orientedCoefficient_coordinates {K : Representative} (z₀ : Circle)
    (f : Complement K → V) (x : R3) :
    chartDensity x • complementCoordinateExtension K z₀ (orientedCoefficient z₀ f) x =
      complementCoordinateExtension K z₀ f x := by
  by_cases hx : x ∈ complementCoordinateOpen K z₀
  · let p := (complementCoordinateDiffeomorph K z₀).symm ⟨x, hx⟩
    have hp : complementCoordinates K z₀ p = x :=
      congrArg Subtype.val ((complementCoordinateDiffeomorph K z₀).apply_symm_apply ⟨x, hx⟩)
    rw [← hp, complementCoordinateExtension_apply, complementCoordinateExtension_apply]
    simp only [orientedCoefficient, smul_smul, mul_inv_cancel₀ (chartDensity_pos _).ne', one_smul]
  · rw [complementCoordinateExtension_zero K z₀ _ hx,
      complementCoordinateExtension_zero K z₀ _ hx, smul_zero]

/-- Actual integrability on both sides and exact cancellation of positive
chart density. No totalized divergent integral is credited. -/
theorem orientedCoefficient_integral [CompleteSpace V] {K : Representative} (z₀ : Circle)
    {f : Complement K → V} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (orientedCoefficient z₀ f) (complementMeasure K) ∧
    Integrable (complementCoordinateExtension K z₀ f) ∧
    (∫ p, orientedCoefficient z₀ f p ∂complementMeasure K) =
      ∫ x, complementCoordinateExtension K z₀ f x := by
  have hi := orientedCoefficient_integrable z₀ hf hs
  have hc := complementMeasure_integral_coordinates_of_integrable K z₀ _ hi
  have he : (fun x : R3 => chartDensity x •
      complementCoordinateExtension K z₀ (orientedCoefficient z₀ f) x) =
      complementCoordinateExtension K z₀ f := funext (orientedCoefficient_coordinates z₀ f)
  rw [he] at hc
  exact ⟨hi, hc⟩

end KnotHolonomy.Dots.Development.ChernSimonsFunctional
