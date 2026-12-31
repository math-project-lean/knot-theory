import KnotHolonomy.Dots.Development.SphereIntegration.RoundMetric
import KnotHolonomy.Family.KnotTubeMap

/-! The exact actual normal-disk derivative at every radius. The normalized
sphere tube is not given a flat product metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap

/-- Exact derivative of the already fixed tube denominator. -/
theorem tubeDenominator_hasFDerivAt (v : E2) :
    HasFDerivAt denominator ((denominator v)⁻¹ • innerSL ℝ v) v := by
  have hq : HasFDerivAt (fun w : E2 => 1 + ‖w‖ ^ 2) (2 • innerSL ℝ v) v := by
    convert (hasFDerivAt_const (1 : ℝ) v).add
      (hasStrictFDerivAt_norm_sq v).hasFDerivAt using 1
    first | rfl | simp
  have h := hq.sqrt (by positivity)
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    dsimp [denominator]
    field_simp
    ring

/-- The scalar correction is minus the cube of the actual radial scale. -/
theorem tubeScale_hasFDerivAt (v : E2) :
    HasFDerivAt scale (-(scale v ^ 3) • innerSL ℝ v) v := by
  have h := (hasFDerivAt_inv (denominator_pos v).ne').comp v
    (tubeDenominator_hasFDerivAt v)
  convert h using 1
  · rfl
  · ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply]
    dsimp [scale]
    ring

/-- Exact normal-fiber derivative of the original ambient tube formula. -/
def tubeFiberDerivative (K : Representative) (s : Circle) (v : E2) : E2 →L[ℝ] E4 :=
  scale v • normalDirectionsCLM K s -
    scale v ^ 3 • (innerSL ℝ v).smulRight (ambientPosition K s + normalDirections K s v)

@[simp] theorem tubeFiberDerivative_apply (K : Representative) (s : Circle) (v w : E2) :
    tubeFiberDerivative K s v w = scale v • normalDirections K s w -
      (scale v ^ 3 * ⟪v, w⟫_ℝ) • (ambientPosition K s + normalDirections K s v) := by
  simp only [tubeFiberDerivative, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  rfl

theorem ambientTube_hasFDerivAt_fiber (K : Representative) (s : Circle) (v : E2) :
    HasFDerivAt (fun w : E2 => ambientTube K (s, w)) (tubeFiberDerivative K s v) v := by
  have hn := (hasFDerivAt_const (ambientPosition K s) v).add
    (normalDirectionsCLM K s).hasFDerivAt
  convert (tubeScale_hasFDerivAt v).smul hn using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    simp only [tubeFiberDerivative_apply, zero_add, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.add_apply]
    change scale v • normalDirections K s w -
      (scale v ^ 3 * ⟪v, w⟫_ℝ) • (ambientPosition K s + normalDirections K s v) = _
    simp only [smul_eq_mul, neg_mul, neg_smul, sub_eq_add_neg]
    rfl

theorem ambientTube_fderiv_fiber (K : Representative) (s : Circle) (v : E2) :
    fderiv ℝ (fun w : E2 => ambientTube K (s, w)) v = tubeFiberDerivative K s v :=
  (ambientTube_hasFDerivAt_fiber K s v).fderiv

end KnotHolonomy.Dots.Development.SphereIntegration
