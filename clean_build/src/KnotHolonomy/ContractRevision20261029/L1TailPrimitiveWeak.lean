import KnotHolonomy.ContractRevision20261029.WeakDerivativeZeroHalfLine
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! The negative tail primitive of a genuine L1 source has the source
as weak derivative, is locally absolutely continuous, and tends to zero.
The weak identity is proved by Fubini, without differentiating an L1
source pointwise or assuming a continuous representative of that source. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261029.L1TailPrimitiveWeak

def negativeTailPrimitive (q : ℝ → ℝ) (t : ℝ) : ℝ := -∫ s in Ioi t, q s

theorem negativeTailPrimitive_eq_interval (q : ℝ → ℝ) (hq : Integrable q) (a t : ℝ) :
    negativeTailPrimitive q t = (∫ s in a..t, q s) - ∫ s in Ioi a, q s := by
  have h := intervalIntegral.integral_interval_add_Ioi
    (a := a) (b := t) hq.integrableOn hq.integrableOn
  dsimp only [negativeTailPrimitive]
  linarith

theorem negativeTailPrimitive_continuous (q : ℝ → ℝ) (hq : Integrable q) :
    Continuous (negativeTailPrimitive q) := by
  have he : negativeTailPrimitive q =
      fun t => (∫ s in (0 : ℝ)..t, q s) - ∫ s in Ioi (0 : ℝ), q s :=
    funext (negativeTailPrimitive_eq_interval q hq 0)
  rw [he]
  exact (hq.continuous_primitive 0).sub continuous_const

theorem negativeTailPrimitive_absolutelyContinuous (q : ℝ → ℝ)
    (hq : Integrable q) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (negativeTailPrimitive q) a b := by
  have he : negativeTailPrimitive q =
      fun t => (∫ s in a..t, q s) - ∫ s in Ioi a, q s :=
    funext (negativeTailPrimitive_eq_interval q hq a)
  rw [he]
  have hp : AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, q s) a b :=
    hq.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => ∫ s in Ioi a, q s) a b := by
    simp only [AbsolutelyContinuousOnInterval,dist_self,Finset.sum_const_zero]
    exact tendsto_const_nhds
  exact hp.fun_sub hc

theorem negativeTailPrimitive_tendsto_zero (q : ℝ → ℝ) :
    Tendsto (negativeTailPrimitive q) atTop (𝓝 0) := by
  change Tendsto (fun t => -∫ s in Ioi t, q s) atTop (𝓝 0)
  have h := (tendsto_integral_Ioi_zero (f := q) (μ := volume) tendsto_id).neg
  simpa only [neg_zero,id_eq] using h

theorem negativeTailPrimitive_norm_le (q : ℝ → ℝ) (t : ℝ) :
    ‖negativeTailPrimitive q t‖ ≤ ∫ s in Ioi t, ‖q s‖ := by
  simpa only [negativeTailPrimitive,norm_neg] using norm_integral_le_integral_norm
    (f := q) (μ := volume.restrict (Ioi t))

/-- The exact weak derivative identity for an L1 source. Every time
test is arbitrary smooth compact, and the derivative is the true deriv. -/
theorem negativeTailPrimitive_weak_derivative
    (q : ℝ → ℝ) (hq : Integrable q)
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (hpc : HasCompactSupport phi) :
    Integrable (fun t => negativeTailPrimitive q t * deriv phi t) ∧
    Integrable (fun t => q t * phi t) ∧
      (∫ t, negativeTailPrimitive q t * deriv phi t) = -(∫ t, q t * phi t) := by
  let F : ℝ × ℝ → ℝ := {p | p.2 < p.1}.indicator (fun p => q p.1 * deriv phi p.2)
  have hd : Integrable (deriv phi) :=
    (hphi.continuous_deriv (by simp)).integrable_of_hasCompactSupport hpc.deriv
  have hF : Integrable F (volume.prod volume) :=
    (hq.mul_prod hd).indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hleft (t : ℝ) : (∫ s, F (s,t)) = (∫ s in Ioi t, q s) * deriv phi t := by
    change (∫ s, (Ioi t).indicator (fun s => q s * deriv phi t) s) = _
    rw [integral_indicator measurableSet_Ioi,integral_mul_const]
  have hright (s : ℝ) : (∫ t, F (s,t)) = q s * phi s := by
    change (∫ t, (Iio s).indicator (fun t => q s * deriv phi t) t) = _
    rw [integral_indicator measurableSet_Iio,integral_const_mul,
      ← integral_Iic_eq_integral_Iio,
      HasCompactSupport.integral_Iic_deriv_eq (hphi.of_le (by simp)) hpc s]
  have hIleft := hF.integral_prod_right.neg
  change Integrable (fun t => -(∫ s, F (s,t))) at hIleft
  have hIright := hF.integral_prod_left
  refine ⟨?_,?_,?_⟩
  · simpa only [hleft,negativeTailPrimitive,neg_mul] using hIleft
  · simpa only [hright] using hIright
  · have he : (∫ t, ∫ s, F (s,t)) = ∫ s, ∫ t, F (s,t) :=
      integral_integral_swap hF.swap
    simpa only [hleft,hright,negativeTailPrimitive,neg_mul,integral_neg] using congrArg Neg.neg he

#print axioms negativeTailPrimitive_absolutelyContinuous
#print axioms negativeTailPrimitive_tendsto_zero
#print axioms negativeTailPrimitive_weak_derivative
end KnotHolonomy.ContractRevision20261029.L1TailPrimitiveWeak
end
