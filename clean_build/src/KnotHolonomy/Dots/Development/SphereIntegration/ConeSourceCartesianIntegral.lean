import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceMeasurable
import KnotHolonomy.Dots.Development.SphereIntegration.ConeNormalPlaneIntegral

/-! Exact native inner measure for arbitrary source functions, with normalized longitude Haar and ordinary E2 volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Actual inner native volume for any measurable longitude/normal function. Exactly one Haar factor remains outside E2 volume. -/
theorem patchedConeMeasure_lintegral_source_haarCartesian (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    {R : ℝ} (hR : R ≤ innerRadius K) (G : Source → ENNReal) (hG : Measurable G) :
    (∫⁻ p in complementTubeBall K R, G (tubeInverse K p) ∂patchedConeMeasure K nu) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s : TubeAngle,
        ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
          (∫⁻ z in Metric.ball (0 : E2) R, G (AddCircle.homeomorphCircle' s, z)) ∂AddCircle.haarAddCircle := by
  have hRt : R ≤ tubeRadius K := hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hf : Measurable (fun p => G (nativeTubeSourceCoordinates K p)) := hG.comp (nativeTubeSourceCoordinates_measurable K)
  let g (s : TubeAngle) (r : ℝ) : ENNReal := ENNReal.ofReal r *
    ∫⁻ z : TubeAngle, G (AddCircle.homeomorphCircle' s, r • circleCoordinates (AddCircle.homeomorphCircle' z)) ∂AddCircle.haarAddCircle
  have hi (s : TubeAngle) :
      (∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R}, ENNReal.ofReal (r : ℝ) *
        ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
          (∫⁻ z : TubeAngle, G (AddCircle.homeomorphCircle' s, (r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z))
            ∂AddCircle.haarAddCircle) ∂tubeRadialMeasure K) =
      ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
        ∫⁻ r in Ioo (0 : ℝ) R, g s r := by
    rw [← tubeRadial_lintegral_restrict K hRt (g s), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro r
    dsimp only [g]
    ac_rfl
  have hn (s : TubeAngle) :
      (∫⁻ z in Metric.ball (0 : E2) R, G (AddCircle.homeomorphCircle' s, z)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) R, g s r := by
    exact normal_ball_lintegral_haar R _ (hG.comp (continuous_const.prodMk continuous_id).measurable)
  calc
    _ = ∫⁻ p in complementTubeBall K R, G (nativeTubeSourceCoordinates K p) ∂patchedConeMeasure K nu := by
      apply setLIntegral_congr_fun (complementTubeBall_isOpen K hRt).measurableSet
      intro p hp
      change G (tubeInverse K p) = G (nativeTubeSourceCoordinates K p)
      rw [nativeTubeSourceCoordinates_eq K (complementTubeBall_subset K hRt hp)]
    _ = ENNReal.ofReal ((2 * Real.pi) ^ 2) *
        (∫⁻ s : TubeAngle, ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
          (∫⁻ r in Ioo (0 : ℝ) R, g s r) ∂AddCircle.haarAddCircle) := by
      rw [patchedConeMeasure_lintegral_inner_haarPolar K hnu hR _ hf]
      simp_rw [nativeTubeSourceCoordinates_polar, hi]
    _ = ENNReal.ofReal (2 * Real.pi) *
        (∫⁻ s : TubeAngle, ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
          (ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) R, g s r) ∂AddCircle.haarAddCircle) := by
      rw [ENNReal.ofReal_pow (by positivity), pow_two, mul_assoc]
      congr 1
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro s
      ac_rfl
    _ = _ := by simp_rw [← hn]

end KnotHolonomy.Dots.Development.SphereIntegration
