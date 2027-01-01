import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The finite-p=2 dominated limit needed to remove the far time cutoff.
Only pointwise eventual equality is used, as supplied by the existing
original Stokes exhaustion scalar. This is a small specialization of
the same pinned-mathlib dominated convergence argument already used for
the native cone cutoff; it introduces no new convergence assumption in
an actual physical caller. SOURCE_ONLY pending kernel verification. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261030.TimeL2DominatedLimit

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  (mu : Measure X)

theorem l2_norm_tendsto_zero_of_dominated_eventually_zero
    (F : ℕ → X → E) (g : X → E) (hg : MemLp g 2 mu)
    (hm : ∀ n, AEStronglyMeasurable (F n) mu)
    (hb : ∀ n, ∀ᵐ x ∂mu, ‖F n x‖ ≤ ‖g x‖)
    (he : ∀ᵐ x ∂mu, ∀ᶠ n : ℕ in atTop, F n x = 0) :
    Tendsto (fun n => eLpNorm (F n) 2 mu) atTop (𝓝 0) := by
  have hb2 (n : ℕ) : ∀ᵐ x ∂mu, ‖F n x‖ₑ^2 ≤ ‖g x‖ₑ^2 := by
    filter_upwards [hb n] with x hx
    apply ENNReal.pow_le_pow_left
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  have hfin : (∫⁻ x, ‖g x‖ₑ^2 ∂mu) ≠ ⊤ := by
    have hpow : eLpNorm g 2 mu ^ (2 : ℕ) = ∫⁻ x, ‖g x‖ₑ^(2 : ℕ) ∂mu := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
        hg.aestronglyMeasurable
    have hgfin : eLpNorm g 2 mu ≠ ⊤ := hg.eLpNorm_ne_top
    rw [← hpow]
    finiteness
  have hl : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ^2 ∂mu) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence'
      (μ := mu) (F := fun n x => ‖F n x‖ₑ^2) (f := fun _ => 0)
      (fun x => ‖g x‖ₑ^2) (fun n => (hm n).enorm.pow_const 2)
      hb2 hfin (by
        filter_upwards [he] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [hx] with n hn
        simp only [hn,enorm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)])
    simpa only [lintegral_zero] using h
  have hnorm (n : ℕ) : eLpNorm (F n) 2 mu =
      (∫⁻ x, ‖F n x‖ₑ^2 ∂mu)^((1 : ℝ)/2) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hm n)]
    norm_num
  have h := hl.ennrpow_const ((1 : ℝ)/2)
  simpa only [← hnorm,ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using h

theorem l2_norm_toReal_tendsto_of_dominated_eventually_eq
    (F : ℕ → X → E) (f g : X → E)
    (hF : ∀ n, MemLp (F n) 2 mu) (hf : MemLp f 2 mu) (hg : MemLp g 2 mu)
    (hb : ∀ n, ∀ᵐ x ∂mu, ‖F n x-f x‖ ≤ ‖g x‖)
    (he : ∀ᵐ x ∂mu, ∀ᶠ n : ℕ in atTop, F n x = f x) :
    Tendsto (fun n => (eLpNorm (F n) 2 mu).toReal) atTop
      (𝓝 (eLpNorm f 2 mu).toReal) := by
  have hzero := l2_norm_tendsto_zero_of_dominated_eventually_zero mu
    (fun n => F n-f) g hg (fun n => ((hF n).sub hf).aestronglyMeasurable) hb (by
      filter_upwards [he] with x hx
      filter_upwards [hx] with n hn
      simp only [Pi.sub_apply,hn,sub_self])
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).mpr hzero
  simpa only [Lp.norm_toLp] using hLp.norm

#print axioms l2_norm_tendsto_zero_of_dominated_eventually_zero
#print axioms l2_norm_toReal_tendsto_of_dominated_eventually_eq
end KnotHolonomy.ContractRevision20261030.TimeL2DominatedLimit
end
