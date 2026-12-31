import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeLength
import KnotHolonomy.Dots.Development.SphereIntegration.TubeNormalMeasurable

/-! Actual inner normal-plane integration, with the true longitudinal length
and exactly one inverse cone parameter. The right-hand normal measure is the
original Euclidean E2 volume. -/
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

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Restriction of the unchanged radial subtype measure to a smaller radius. -/
theorem tubeRadial_lintegral_restrict (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (f : ℝ → ENNReal) :
    (∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R}, f r ∂tubeRadialMeasure K) =
      ∫⁻ r in Ioo (0 : ℝ) R, f r := by
  have hs : (fun r : TubeRadial K => (r : ℝ)) '' {r : TubeRadial K | (r : ℝ) < R} = Ioo (0 : ℝ) R := by
    ext r
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.property.1, hr⟩
    · intro hr
      exact ⟨⟨r, hr.1, lt_of_lt_of_le hr.2 hR⟩, hr.2, rfl⟩
  rw [tubeRadialMeasure, setLIntegral_subtype measurableSet_Ioo, hs]

/-- Genuine native integral of a measurable function of the actual normal
coordinate on the inner tube. Both normalized Haar factors have been converted. -/
theorem patchedConeMeasure_lintegral_normal (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    {R : ℝ} (hR : R ≤ innerRadius K) (F : E2 → ENNReal) (hF : Measurable F) :
    (∫⁻ p in complementTubeBall K R, F ((tubeInverse K p).2) ∂patchedConeMeasure K nu) =
      ENNReal.ofReal (actualLongitudeLength K / nu) *
        ∫⁻ z in Metric.ball (0 : E2) R, F z := by
  have hRt : R ≤ tubeRadius K := hR.trans
    ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hf : Measurable (fun p => F (nativeTubeNormal K p)) := hF.comp (nativeTubeNormal_measurable K)
  let g : ℝ → ENNReal := fun r => ENNReal.ofReal r *
    ∫⁻ z : TubeAngle, F (r • circleCoordinates (AddCircle.homeomorphCircle' z)) ∂AddCircle.haarAddCircle
  have hi (s : TubeAngle) :
      (∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R}, ENNReal.ofReal (r : ℝ) *
        ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
          (∫⁻ z : TubeAngle, F ((r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z))
            ∂AddCircle.haarAddCircle) ∂tubeRadialMeasure K) =
      ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
        ∫⁻ r in Ioo (0 : ℝ) R, g r := by
    rw [← tubeRadial_lintegral_restrict K hRt g,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro r
    dsimp only [g]
    ac_rfl
  calc
    _ = ∫⁻ p in complementTubeBall K R, F (nativeTubeNormal K p) ∂patchedConeMeasure K nu := by
      apply setLIntegral_congr_fun (complementTubeBall_isOpen K hRt).measurableSet
      intro p hp
      change F ((tubeInverse K p).2) = F (nativeTubeNormal K p)
      rw [nativeTubeNormal_eq K (complementTubeBall_subset K hRt hp)]
    _ = ENNReal.ofReal ((2 * Real.pi) ^ 2) *
        (∫⁻ s : TubeAngle, ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
          (∫⁻ r in Ioo (0 : ℝ) R, g r) ∂AddCircle.haarAddCircle) := by
      rw [patchedConeMeasure_lintegral_inner_haarPolar K hnu hR _ hf]
      simp_rw [nativeTubeNormal_polar, hi]
    _ = ENNReal.ofReal ((2 * Real.pi) ^ 2) *
        ((∫⁻ s : TubeAngle, ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu)
          ∂AddCircle.haarAddCircle) * (∫⁻ r in Ioo (0 : ℝ) R, g r)) := by
      have hm : Measurable (fun s : TubeAngle =>
          ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu)) :=
        (((tubeLongitudinalSpeed_continuous K).comp
          AddCircle.homeomorphCircle'.continuous).measurable.div_const nu).ennreal_ofReal
      rw [lintegral_mul_const _ hm]
    _ = (ENNReal.ofReal (2 * Real.pi) *
        (∫⁻ s : TubeAngle, ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu)
          ∂AddCircle.haarAddCircle)) *
        (ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) R, g r) := by
      rw [ENNReal.ofReal_pow (by positivity), pow_two]
      ac_rfl
    _ = _ := by
      rw [← actualLongitudeLength_div_ofReal K hnu, normal_ball_lintegral_haar R F hF]

end KnotHolonomy.Dots.Development.SphereIntegration
