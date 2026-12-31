import KnotHolonomy.Dots.Development.SphereIntegration.TubeCoordinateIntegration
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Actual Euclidean E2 polar measure, transferred through its genuine real
Hilbert isometry to the complex plane. The radial factor is not declared. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold MeasureTheory
open scoped InnerProductSpace Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotBoundaryTorus

/-- The literal normal-plane polar parameterization in the fixed source framing. -/
def normalPolarMap (p : ℝ × ℝ) : E2 := p.1 • circleCoordinates (Circle.exp p.2)

theorem normalPolarMap_continuous : Continuous normalPolarMap :=
  continuous_fst.smul (circleCoordinates_contMDiff.continuous.comp
    (Circle.exp.continuous.comp continuous_snd))

theorem normalPolarMap_norm (p : ℝ × ℝ) : ‖normalPolarMap p‖ = |p.1| := by
  rw [normalPolarMap, norm_smul, circleCoordinates_norm, mul_one, Real.norm_eq_abs]

theorem normalPolarMap_eq_complex (p : ℝ × ℝ) :
    Complex.orthonormalBasisOneI.repr (Complex.polarCoord.symm p) = normalPolarMap p := by
  change Complex.orthonormalBasisOneI.repr (Complex.polarCoord.symm p) =
    p.1 • Complex.orthonormalBasisOneI.repr (Circle.exp p.2 : ℂ)
  rw [← map_smul]
  congr 1
  apply Complex.ext <;>
    simp [Complex.polarCoord_symm_apply, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Genuine nonnegative Euclidean polar integration on the unchanged E2.
The linear isometry preserves the actual volume, not merely the topology. -/
theorem normal_lintegral_polar (F : E2 → ENNReal) :
    (∫⁻ v : E2, F v) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * F (normalPolarMap p) := by
  have he : MeasurableEmbedding Complex.orthonormalBasisOneI.repr :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding
  have hv := Complex.orthonormalBasisOneI.repr.measurePreserving.lintegral_comp_emb he F
  have hp := Complex.lintegral_comp_polarCoord_symm (fun z : ℂ => F (Complex.orthonormalBasisOneI.repr z))
  rw [← hv, ← hp]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p _
  dsimp only
  rw [normalPolarMap_eq_complex]
  rfl

/-- Restricting the actual Euclidean normal measure to a ball gives exactly
the positive radial interval (0,R), with the genuine polar r factor. -/
theorem normal_ball_lintegral_polar (R : ℝ) (F : E2 → ENNReal) (hF : Measurable F) :
    (∫⁻ v in Metric.ball (0 : E2) R, F v) =
      ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ theta in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * F (normalPolarMap (r, theta)) := by
  have h := normal_lintegral_polar ((Metric.ball (0 : E2) R).indicator F)
  rw [lintegral_indicator measurableSet_ball] at h
  have he : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * (Metric.ball (0 : E2) R).indicator F (normalPolarMap p)) =
      ∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * F (normalPolarMap p) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 < R} :=
      (isOpen_lt continuous_fst continuous_const).measurableSet
    calc
      _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          {p : ℝ × ℝ | p.1 < R}.indicator
            (fun q => ENNReal.ofReal q.1 * F (normalPolarMap q)) p := by
        apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        intro p hp
        have hn : normalPolarMap p ∈ Metric.ball (0 : E2) R ↔ p.1 < R := by
          rw [Metric.mem_ball, dist_zero_right, normalPolarMap_norm, abs_of_pos hp.1]
        by_cases hr : p.1 < R <;> simp [hn, hr]
      _ = _ := by
        have hset : {p : ℝ × ℝ | p.1 < R} ∩ (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) =
            Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
          ext p
          simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioi, mem_Ioo]
          tauto
        rw [lintegral_indicator hs, Measure.restrict_restrict hs, hset]
  rw [he] at h
  rw [h]
  change (∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 * F (normalPolarMap p) ∂(volume : Measure ℝ).prod volume) = _
  rw [← Measure.prod_restrict, lintegral_prod]
  exact (measurable_fst.ennreal_ofReal.mul (hF.comp normalPolarMap_continuous.measurable)).aemeasurable

end KnotHolonomy.Dots.Development.SphereIntegration
