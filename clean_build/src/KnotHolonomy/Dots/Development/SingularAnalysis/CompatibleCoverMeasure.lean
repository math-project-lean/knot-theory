import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverRotations
import KnotHolonomy.Dots.Development.SphereIntegration.NormalHaarIntegration
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Actual Euclidean normal-plane volume under the radius-preserving integer
angle cover. The degree in the cone measure is retained separately. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open ReferenceConnection NormalCone SphereIntegration
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The actual radius-preserving angle cover is continuous even at the origin. -/
theorem coverMap_continuous (n : ℕ) : Continuous (coverMap n) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have h0 : coverMap n 0 = 0 := by simp [coverMap]
    rw [ContinuousAt, h0]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [ContinuousAt, coverMap_norm, norm_zero] using (continuous_norm.continuousAt : ContinuousAt (fun z : E2 => ‖z‖) 0)
  · exact (coverMap_contDiffAt n hz).continuousAt

/-- The quotient-circle identification respects integer angular multiplication. -/
theorem tubeAngle_circle_nsmul (n : ℕ) (s : TubeAngle) :
    AddCircle.homeomorphCircle' (n • s) = (AddCircle.homeomorphCircle' s)^n := by
  induction s using QuotientAddGroup.induction_on
  rename_i t
  rw [← AddCircle.coe_nsmul]
  simp only [AddCircle.homeomorphCircle'_apply_mk, nsmul_eq_mul]
  apply Subtype.ext
  simp only [Circle.coe_exp, Circle.coe_pow, ← Complex.exp_nat_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  congr 1
  ring

/-- Every nonzero integer angular multiplication preserves normalized Haar probability. -/
theorem tubeAngle_nsmul_measurePreserving {n : ℕ} (hn : n ≠ 0) :
    MeasurePreserving (fun s : TubeAngle => n • s) AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  simpa only [natCast_zsmul] using
    (Measure.measurePreserving_zsmul (AddCircle.haarAddCircle : Measure TubeAngle)
      (by exact_mod_cast hn : (n : ℤ) ≠ 0))

/-- Literal polar action of the actual E2 cover on each positive radius. -/
theorem coverMap_haar_polar (n : ℕ) {r : ℝ} (hr : 0 < r) (s : TubeAngle) :
    coverMap n (r • circleCoordinates (AddCircle.homeomorphCircle' s)) =
      r • circleCoordinates (AddCircle.homeomorphCircle' (n • s)) := by
  induction s using QuotientAddGroup.induction_on
  rename_i t
  rw [← AddCircle.coe_nsmul]
  simp only [AddCircle.homeomorphCircle'_apply_mk, nsmul_eq_mul]
  exact coverMap_polarPoint n (p := (r,t)) hr

/-- At every positive radius the genuine angular cover preserves the full Haar integral. -/
theorem coverMap_angular_lintegral {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    (F : E2 → ENNReal) (hF : Measurable F) :
    (∫⁻ s : TubeAngle, F (coverMap n (r • circleCoordinates (AddCircle.homeomorphCircle' s)))
      ∂AddCircle.haarAddCircle) =
      ∫⁻ s : TubeAngle, F (r • circleCoordinates (AddCircle.homeomorphCircle' s))
        ∂AddCircle.haarAddCircle := by
  simp_rw [coverMap_haar_polar n hr]
  exact (tubeAngle_nsmul_measurePreserving hn).lintegral_comp
    (hF.comp ((circleCoordinates_contMDiff.continuous.comp
      AddCircle.homeomorphCircle'.continuous).const_smul r).measurable)

/-- The actual Euclidean normal-ball integral of a lifted scalar density is unchanged.
This statement uses ordinary Euclidean volume on both sides. -/
theorem coverMap_ball_lintegral {n : ℕ} (hn : n ≠ 0) (R : ℝ)
    (F : E2 → ENNReal) (hF : Measurable F) :
    (∫⁻ z in Metric.ball (0 : E2) R, F (coverMap n z)) =
      ∫⁻ z in Metric.ball (0 : E2) R, F z := by
  rw [normal_ball_lintegral_haar R (fun z => F (coverMap n z)) (hF.comp (coverMap_continuous n).measurable),
    normal_ball_lintegral_haar R F hF]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [coverMap_angular_lintegral hn hr.1 F hF]

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
