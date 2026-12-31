import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupSquareAlgebra

/-! # Actual physical radial cutoff derivatives in the two native charts -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupChartRadiusSq (v : ℂ × ℂ) : ℝ := (1 + Complex.normSq v.1) * Complex.normSq v.2

def blowupChartRadiusDifferential (v : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  Complex.normSq v.2 • (tautologicalNormSqDifferential v.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    (1 + Complex.normSq v.1) • (tautologicalNormSqDifferential v.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem blowupChartRadiusSq_hasFDerivAt (v : ℂ × ℂ) :
    HasFDerivAt blowupChartRadiusSq (blowupChartRadiusDifferential v) v := by
  have hD := (hasFDerivAt_const (x := v) (1 : ℝ)).add
    ((tautologicalNormSq_hasFDerivAt v.1).comp v (hasFDerivAt_fst (𝕜 := ℝ)))
  have hU := (tautologicalNormSq_hasFDerivAt v.2).comp v (hasFDerivAt_snd (𝕜 := ℝ))
  have h := hD.mul hU
  change HasFDerivAt blowupChartRadiusSq _ v at h
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro u
  change Complex.normSq v.2 * tautologicalNormSqDifferential v.1 u.1 +
      (1 + Complex.normSq v.1) * tautologicalNormSqDifferential v.2 u.2 =
    (1 + Complex.normSq v.1) * tautologicalNormSqDifferential v.2 u.2 +
      Complex.normSq v.2 * (0 + tautologicalNormSqDifferential v.1 u.1)
  ring

def blowupChartCutoff (b : ℝ) (v : ℂ × ℂ) : ℝ := blowupRadialCutoff b (blowupChartRadiusSq v)

theorem blowupChartCutoff_hasFDerivAt (b : ℝ) (v : ℂ × ℂ) :
    HasFDerivAt (blowupChartCutoff b)
      (deriv (blowupRadialCutoff b) (blowupChartRadiusSq v) • blowupChartRadiusDifferential v) v := by
  have hρ := ((blowupRadialCutoff_smooth b).differentiable (by simp) (blowupChartRadiusSq v)).hasDerivAt
  exact hρ.comp_hasFDerivAt v (blowupChartRadiusSq_hasFDerivAt v)

theorem localBlowupCutoff_north_expression (b : ℝ) : localBlowupCutoff b ∘ northBlowupFrom = blowupChartCutoff b := by
  funext v
  change blowupRadialCutoff b (blowupPhysicalRadiusSq (northBlowupFrom v)) = _
  rw [blowupPhysicalRadiusSq_eq, northBlowupFrom_physical_radius_sq]
  rfl

theorem localBlowupCutoff_south_expression (b : ℝ) : localBlowupCutoff b ∘ southBlowupFrom = blowupChartCutoff b := by
  funext v
  change blowupRadialCutoff b (blowupPhysicalRadiusSq (southBlowupFrom v)) = _
  rw [blowupPhysicalRadiusSq_eq, southBlowupFrom_physical_radius_sq]
  rfl

theorem blowupChartCutoff_vertical_one (b : ℝ) (v : ℂ × ℂ) :
    fderiv ℝ (blowupChartCutoff b) v (0,1) =
      2 * (1 + Complex.normSq v.1) * deriv (blowupRadialCutoff b) (blowupChartRadiusSq v) * v.2.re := by
  rw [(blowupChartCutoff_hasFDerivAt b v).fderiv]
  simp [blowupChartRadiusDifferential, tautologicalNormSqDifferential]
  ring

theorem blowupChartCutoff_vertical_I (b : ℝ) (v : ℂ × ℂ) :
    fderiv ℝ (blowupChartCutoff b) v (0,Complex.I) =
      2 * (1 + Complex.normSq v.1) * deriv (blowupRadialCutoff b) (blowupChartRadiusSq v) * v.2.im := by
  rw [(blowupChartCutoff_hasFDerivAt b v).fderiv]
  simp [blowupChartRadiusDifferential, tautologicalNormSqDifferential]
  ring

end KnotHolonomy.Dots.Development.ImmersedCobordism
