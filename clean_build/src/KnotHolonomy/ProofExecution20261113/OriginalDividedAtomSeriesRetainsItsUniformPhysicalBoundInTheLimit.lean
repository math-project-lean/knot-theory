import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set
open scoped _root_.Topology ENNReal NNReal BigOperators
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalDividedAtomSeriesRetainsItsUniformPhysicalBoundInTheLimit

universe u v

private theorem limit_bound {X : Type u} {E : Type v} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {g : ℕ → Lp E 2 μ} {G : Lp E 2 μ}
    {R : ℝ} (ht : Tendsto g atTop (𝓝 G)) (hb : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ R) :
    ∀ᵐ x ∂μ, ‖G x‖ ≤ R := by
  obtain ⟨s, _hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hlim, ae_all_iff.mpr hb] with x hx hbx
  exact le_of_tendsto hx.norm (Eventually.of_forall fun n => hbx (s n))

theorem the_original_divided_series_and_its_actual_ltwo_limit_retain_the_same_pointwise_budget :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) (c : ℕ → ℝ) (b : lp (fun _ : ℕ => ℝ) 1)
    (H : ℕ → ℕ → Lp E 2 μ) (f : ℕ → Lp E 2 μ) (F : Lp E 2 μ) (C : ℝ),
    0 ≤ C → (∀ i, 0 < c i) →
    (∀ n i, ∀ᵐ x ∂μ, ‖H n i x‖ ≤ C * c i) →
    (∀ n, HasSum (fun i => (b i / c i) • H n i) (f n)) →
    Tendsto f atTop (𝓝 F) →
    (∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ C * ‖b‖) ∧
    (∀ᵐ x ∂μ, ‖F x‖ ≤ C * ‖b‖) := by
  intro X E _ _ _ μ c b H f F C hC hc hH hsum hlim
  have hstage (n : ℕ) : ∀ᵐ x ∂μ, ‖f n x‖ ≤ C * ‖b‖ := by
    let t := fun i => (b i / c i) • H n i
    have ht (i : ℕ) : ∀ᵐ x ∂μ, ‖t i x‖ ≤ C * ‖b i‖ := by
      filter_upwards [Lp.coeFn_smul (b i / c i) (H n i), hH n i] with x hsm hbound
      unfold t
      rw [hsm, Pi.smul_apply, norm_smul]
      refine (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq ?_
      rw [norm_div, Real.norm_of_nonneg (hc i).le]
      calc
        ‖b i‖ / c i * (C * c i) = C * (‖b i‖ / c i * c i) := by ring
        _ = C * ‖b i‖ := by rw [div_mul_cancel₀ _ (hc i).ne']
    refine limit_bound (hsum n).tendsto_sum_nat ?_
    intro N
    have hb : ∑ i ∈ Finset.range N, ‖b i‖ ≤ ‖b‖ := by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using
        lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) b (Finset.range N)
    change ∀ᵐ x ∂μ, ‖(∑ i ∈ Finset.range N, t i) x‖ ≤ C * ‖b‖
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) t, ae_all_iff.mpr ht] with x hx htx
    rw [hx]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => htx i).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hb hC
  exact ⟨hstage, limit_bound hlim hstage⟩

end KnotHolonomy.ProofExecution20261113.OriginalDividedAtomSeriesRetainsItsUniformPhysicalBoundInTheLimit
