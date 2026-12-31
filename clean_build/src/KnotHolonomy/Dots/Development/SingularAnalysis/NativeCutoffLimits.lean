import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffEnergy
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual native value and first-order energy limits, using the genuine finite
spatial cone measure and a constructed sequence of admissible cutoff widths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open ReferenceConnection SphereIntegration

/-- A concrete sequence with every term admissible for the actual native inner tube. -/
def nativeCutoffWidth (K : Representative) (n : ℕ) : ℝ := (n : ℝ) + 1 + |Real.log (innerRadius K)|

theorem nativeCutoffWidth_pos (K : Representative) (n : ℕ) : 0 < nativeCutoffWidth K n := by
  dsimp [nativeCutoffWidth]
  positivity

theorem nativeCutoffWidth_small (K : Representative) (n : ℕ) :
    Real.exp (-nativeCutoffWidth K n) < innerRadius K := by
  calc
    _ < Real.exp (Real.log (innerRadius K)) := by
      apply Real.exp_lt_exp.mpr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have ha := neg_abs_le (Real.log (innerRadius K))
      dsimp [nativeCutoffWidth]
      linarith
    _ = _ := Real.exp_log (innerRadius_pos K)

theorem nativeCutoffWidth_tendsto (K : Representative) : Tendsto (nativeCutoffWidth K) atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  dsimp [nativeCutoffWidth]
  linarith [abs_nonneg (Real.log (innerRadius K))]

theorem nativeCutoff_eventually_admissible (K : Representative) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (-L) < innerRadius K := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds (innerRadius_pos K))] with L hL hr
  exact ⟨hL, hr⟩

/-- Genuine value convergence on the actual finite spatial cone measure. -/
theorem nativeCutoffError_value_tendsto (K : Representative) {nu : ℝ} (hnu : 0 < nu) :
    Tendsto (fun L : ℝ => ∫ p, nativeCutoffError K L p ^ 2 ∂patchedConeMeasure K nu) atTop (𝓝 0) := by
  let := patchedConeMeasure_isFinite K hnu
  have hmeas : ∀ᶠ L : ℝ in atTop, AEStronglyMeasurable
      (fun p => nativeCutoffError K L p ^ 2) (patchedConeMeasure K nu) := by
    filter_upwards [nativeCutoff_eventually_admissible K] with L hL
    exact (((nativeCutoffError_contMDiff K hL.1
      (hL.2.trans (innerRadius_lt_outerRadius K)).le).continuous).pow 2).aestronglyMeasurable
  have hbound : ∀ᶠ L : ℝ in atTop, ∀ᵐ p ∂patchedConeMeasure K nu,
      ‖nativeCutoffError K L p ^ 2‖ ≤ 1 := Eventually.of_forall (fun L => Eventually.of_forall (fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := nativeCutoffError_range K L p
    nlinarith))
  have hlim : ∀ᵐ p ∂patchedConeMeasure K nu,
      Tendsto (fun L : ℝ => nativeCutoffError K L p ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with p
    apply tendsto_const_nhds.congr'
    filter_upwards [nativeCutoff_eventually_one K p] with L hL
    simp [nativeCutoffError, hL]
  simpa using tendsto_integral_filter_of_dominated_convergence (fun _ : Complement K => (1 : ℝ))
    hmeas hbound (integrable_const 1) hlim

/-- Actual native differential energy tends to zero with the correct length/nu normalization. -/
theorem nativeEnergy_tendsto_zero (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) :
    Tendsto (fun L : ℝ => ∫ p, nativeEnergy K nu z₀ L p ∂patchedConeMeasure K nu) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ =>
      ((actualLongitudeLength K / nu) * (2 * Real.pi * transitionEnergy)) * L⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (actualLongitudeLength K / nu) * (2 * Real.pi * transitionEnergy))).mul
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply ht.congr'
  filter_upwards [nativeCutoff_eventually_admissible K] with L hL
  rw [nativeEnergy_integral K hL.1 hnu z₀ hL.2]
  rw [div_eq_mul_inv]
  ring

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
