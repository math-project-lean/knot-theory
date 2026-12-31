import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceAxisCutoff
import KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalPlaneEnergy
import KnotHolonomy.Dots.Development.SphereIntegration.ConeNormalPlaneIntegral

/-! Exact true-speed normalization and vanishing normal cutoff energy on the
actual regular source volume, without a cone factor being inserted twice. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry
open SphereIntegration ReferenceConnection DiagonalCutoff
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The regular cover has exactly true longitude length times ordinary E2-ball
volume for functions of the normal coordinate. There is no inverse cone factor. -/
theorem regularSourceMeasure_lintegral_normal (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : E2 → ENNReal) (hF : Measurable F) :
    (∫⁻ x, F x.2 ∂regularTubeSourceMeasure K R) =
      ENNReal.ofReal (actualLongitudeLength K) * ∫⁻ z in Metric.ball (0 : E2) R,F z := by
  rw [regularTubeSourceMeasure_lintegral_eq_scaled_native K (by norm_num : (0 : ℝ)<1) hR
    (fun x : Source => F x.2) (hF.comp (continuous_snd : Continuous (fun x : Source => x.2)).measurable)]
  rw [ENNReal.ofReal_one,one_mul,patchedConeMeasure_lintegral_normal K (by norm_num : (0 : ℝ)<1) hR F hF]
  simp

/-- The real coefficient is the literal ordinary normal differential energy. -/
def regularSourcePlaneEnergy (L : ℝ) (x : Source) : ℝ := planeEnergy L x.2

/-- A genuine finite upper bound for every positive logarithmic width; the
normal ball can only decrease the full ordinary plane energy. -/
theorem regularSourcePlaneEnergy_lintegral_le (K : Representative) {R L : ℝ}
    (hR : R ≤ innerRadius K) (hL : 0 < L) :
    (∫⁻ x, ENNReal.ofReal (regularSourcePlaneEnergy L x) ∂regularTubeSourceMeasure K R) ≤
      ENNReal.ofReal (actualLongitudeLength K * (2 * Real.pi * transitionEnergy / L)) := by
  change (∫⁻ x : Source, ENNReal.ofReal (planeEnergy L x.2) ∂regularTubeSourceMeasure K R) ≤ _
  rw [regularSourceMeasure_lintegral_normal K hR _ (planeEnergy_measurable L).ennreal_ofReal,
    ENNReal.ofReal_mul (actualLongitudeLength_pos K).le]
  have hb : (∫⁻ z in Metric.ball (0 : E2) R, ENNReal.ofReal (planeEnergy L z)) ≤
      ENNReal.ofReal (2 * Real.pi * transitionEnergy / L) := by
    rw [← planeEnergy_lintegral hL]
    exact setLIntegral_le_lintegral _ _
  exact mul_le_mul_right hb _

theorem regularSourcePlaneEnergy_integrable (K : Representative) {R L : ℝ}
    (hR : R ≤ innerRadius K) (hL : 0 < L) :
    Integrable (regularSourcePlaneEnergy L) (regularTubeSourceMeasure K R) := by
  refine ⟨((planeEnergy_measurable L).comp (continuous_snd : Continuous (fun x : Source => x.2)).measurable).aestronglyMeasurable, ?_⟩
  have hn : ∀ᵐ x ∂regularTubeSourceMeasure K R, 0 ≤ regularSourcePlaneEnergy L x :=
    Eventually.of_forall fun x => planeEnergy_nonneg L x.2
  rw [hasFiniteIntegral_iff_ofReal hn]
  exact (regularSourcePlaneEnergy_lintegral_le K hR hL).trans_lt ENNReal.ofReal_lt_top

/-- Ordinary real energy is bounded with the literal knot length, not a
unit-speed substitution. -/
theorem regularSourcePlaneEnergy_integral_le (K : Representative) {R L : ℝ}
    (hR : R ≤ innerRadius K) (hL : 0 < L) :
    (∫ x, regularSourcePlaneEnergy L x ∂regularTubeSourceMeasure K R) ≤
      actualLongitudeLength K * (2 * Real.pi * transitionEnergy / L) := by
  have he := regularSourcePlaneEnergy_lintegral_le K hR hL
  rw [← ofReal_integral_eq_lintegral_ofReal (regularSourcePlaneEnergy_integrable K hR hL)
    (Eventually.of_forall fun x => planeEnergy_nonneg L x.2)] at he
  have hn : 0 ≤ actualLongitudeLength K * (2 * Real.pi * transitionEnergy / L) :=
    mul_nonneg (actualLongitudeLength_pos K).le
      (div_nonneg (mul_nonneg (by positivity) transitionEnergy_nonneg) hL.le)
  exact (ENNReal.ofReal_le_ofReal_iff hn).mp he

/-- Actual regular-source normal cutoff energy tends to zero. This is the
energy input for the subsequent full Clifford commutator and weak axis limit. -/
theorem regularSourcePlaneEnergy_tendsto_zero (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    Tendsto (fun L : ℝ => ∫ x, regularSourcePlaneEnergy L x ∂regularTubeSourceMeasure K R)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => actualLongitudeLength K * (2 * Real.pi * transitionEnergy / L)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,mul_assoc] using
      (tendsto_const_nhds (x := actualLongitudeLength K * (2 * Real.pi * transitionEnergy))).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hlo : ∀ᶠ L : ℝ in atTop,
      0 ≤ ∫ x, regularSourcePlaneEnergy L x ∂regularTubeSourceMeasure K R :=
    Eventually.of_forall fun L => integral_nonneg (fun x : Source => planeEnergy_nonneg L x.2)
  have hhi : ∀ᶠ L : ℝ in atTop,
      (∫ x, regularSourcePlaneEnergy L x ∂regularTubeSourceMeasure K R) ≤
        actualLongitudeLength K * (2 * Real.pi * transitionEnergy / L) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact regularSourcePlaneEnergy_integral_le K hR hL
  exact squeeze_zero' hlo hhi ht

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
