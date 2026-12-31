import KnotHolonomy.Dots.Development.SphereIntegration.ConeInnerPolarDensity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual longitude length, retaining true speed and normalized Haar measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotBoundaryTorus

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def actualLongitudeLength (K : Representative) : ℝ :=
  (2 * Real.pi) * ∫ s : TubeAngle, tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s)
    ∂AddCircle.haarAddCircle

theorem tubeLongitudeSpeed_integrable (K : Representative) :
    Integrable (fun s : TubeAngle => tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s))
      AddCircle.haarAddCircle :=
  ((tubeLongitudinalSpeed_continuous K).comp AddCircle.homeomorphCircle'.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem actualLongitudeLength_pos (K : Representative) : 0 < actualLongitudeLength K := by
  unfold actualLongitudeLength
  apply mul_pos (by positivity)
  rw [integral_pos_iff_support_of_nonneg
    (fun s => (tubeLongitudinalSpeed_pos K (AddCircle.homeomorphCircle' s)).le)
    (tubeLongitudeSpeed_integrable K)]
  have hs : Function.support (fun s : TubeAngle => tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s)) = univ := by
    ext s
    simp [Function.mem_support, (tubeLongitudinalSpeed_pos K _).ne']
  rw [hs]
  simp

/-- Conversion of normalized longitude Haar integration to the true length factor. -/
theorem actualLongitudeLength_div_ofReal (K : Representative) {nu : ℝ} (hnu : 0 < nu) :
    ENNReal.ofReal (actualLongitudeLength K / nu) = ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ s : TubeAngle, ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu)
        ∂AddCircle.haarAddCircle := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((tubeLongitudeSpeed_integrable K).div_const nu)
    (Filter.Eventually.of_forall (fun s => div_nonneg (tubeLongitudinalSpeed_pos K _).le hnu.le))]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi), integral_div]
  congr 1
  unfold actualLongitudeLength
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
