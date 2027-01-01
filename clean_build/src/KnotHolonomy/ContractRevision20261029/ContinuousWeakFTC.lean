import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Convert

/-! Continuous one-dimensional weak derivatives satisfy the actual
fundamental theorem of calculus. This supplies finite boundary values
for the later weak rectangle Stokes calculation, without assuming
classical differentiability of the original coefficient. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace KnotHolonomy.ContractRevision20261029.ContinuousWeakFTC

private def shrinkingBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- A continuous function with zero weak derivative is actually constant.
Only its mollifications are differentiated. Their values converge to the
same original continuous function at the specified endpoints. -/
theorem continuous_eq_of_weak_deriv_zero
    (f : ℝ → ℝ) (hf : Continuous f)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, f t * deriv φ t) = 0) (x y : ℝ) : f x = f y := by
  let M (n : ℕ) : ℝ → ℝ := (shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hd (n : ℕ) (z : ℝ) : HasDerivAt (M n) 0 z := by
    let ρ := (shrinkingBump n).normed volume
    have hρ : ContDiff ℝ ∞ ρ := (shrinkingBump n).contDiff_normed
    have hρc : HasCompactSupport ρ := (shrinkingBump n).hasCompactSupport_normed
    have hφ : ContDiff ℝ ∞ (fun t : ℝ => ρ (z-t)) :=
      hρ.comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport (fun t : ℝ => ρ (z-t)) :=
      hρc.comp_homeomorph (Homeomorph.subLeft z)
    have hφd (t : ℝ) : deriv (fun t : ℝ => ρ (z-t)) t = -deriv ρ (z-t) := by
      have h := ((hρ.differentiable (by simp)).differentiableAt.hasDerivAt.comp t
        ((hasDerivAt_const t z).sub (hasDerivAt_id t))).deriv
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, zero_sub, mul_neg_one] using h
    have hw := hweak (fun t : ℝ => ρ (z-t)) hφ hφc
    have hm := hρc.hasDerivAt_convolution_left (μ := volume) (lsmul ℝ ℝ)
      (hρ.of_le (by simp)) hf.locallyIntegrable z
    have hconv : (deriv ρ ⋆[lsmul ℝ ℝ, volume] f) z = 0 := by
      rw [convolution_eq_swap]
      simp only [lsmul_apply, smul_eq_mul]
      simp_rw [hφd, mul_neg, integral_neg] at hw
      have hzero : (∫ t, f t * deriv ρ (z-t)) = 0 := neg_eq_zero.mp hw
      simpa only [mul_comm] using hzero
    rw [hconv] at hm
    exact hm
  have hconst (n : ℕ) (x y : ℝ) : M n x = M n y :=
    is_const_of_deriv_eq_zero (fun z => (hd n z).differentiableAt)
      (fun z => (hd n z).deriv) x y
  have hsmall : Tendsto (fun n => (shrinkingBump n).rOut) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx : Tendsto (fun n => M n x) atTop (𝓝 (f x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hsmall hf x
  have hy : Tendsto (fun n => M n y) atTop (𝓝 (f y)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hsmall hf y
  exact tendsto_nhds_unique hx (hy.congr (fun n => hconst n y x))

/-- The actual finite-interval fundamental theorem for a continuous weak
derivative. Neither differentiability nor endpoint trace is an input. -/
theorem intervalIntegral_eq_sub_of_continuous_weak_deriv
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, f t * deriv φ t) = -(∫ t, g t * φ t)) (a b : ℝ) :
    (∫ t in a..b, g t) = f b - f a := by
  let G : ℝ → ℝ := fun t => ∫ x in a..t, g x
  have hdG (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.mpr (fun t => (hdG t).continuousAt)
  have hdiff : Continuous (fun t => f t-G t) := hf.sub hG
  have hweakdiff : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, (f t-G t) * deriv φ t) = 0 := by
    intro φ hφ hφc
    have hφd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hφdc : HasCompactSupport (deriv φ) := hφc.deriv
    have hfg : Integrable (fun t => G t * φ t) :=
      (hG.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have hgg : Integrable (fun t => g t * φ t) :=
      (hg.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have hgd : Integrable (fun t => G t * deriv φ t) :=
      (hG.mul hφd).integrable_of_hasCompactSupport hφdc.mul_left
    have hfd : Integrable (fun t => f t * deriv φ t) :=
      (hf.mul hφd).integrable_of_hasCompactSupport hφdc.mul_left
    have hdGeq : deriv G = g := funext (fun t => (hdG t).deriv)
    have hparts : (∫ t, G t * deriv φ t) = -(∫ t, g t * φ t) := by
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (f := G) (g := φ) (v := (1 : ℝ))
        (by simpa only [fderiv_apply_one_eq_deriv, hdGeq] using hgg)
        (by simpa only [fderiv_apply_one_eq_deriv] using hgd) hfg
        (fun t _ => (hdG t).differentiableAt)
        (fun t _ => (hφ.differentiable (by simp)).differentiableAt)
      simpa only [fderiv_apply_one_eq_deriv, hdGeq] using h
    simp_rw [sub_mul]
    rw [integral_sub hfd hgd, hweak φ hφ hφc, hparts, sub_self]
  have he := continuous_eq_of_weak_deriv_zero (fun t => f t-G t) hdiff hweakdiff b a
  have ha : G a = 0 := by simp [G]
  rw [ha, sub_zero] at he
  change f b - (∫ t in a..b, g t) = f a at he
  linarith

#print axioms continuous_eq_of_weak_deriv_zero
#print axioms intervalIntegral_eq_sub_of_continuous_weak_deriv

end KnotHolonomy.ContractRevision20261029.ContinuousWeakFTC
end
