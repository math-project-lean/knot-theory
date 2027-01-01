import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Passing a uniform original-core Lp difference estimate to the SAME
limit already identified in measure. No independent Lp representative is
substituted for that limit. This applies to the local L4 estimates at p=4. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  (μ : Measure α) (p : ℝ≥0∞)

theorem nativeLp_tendsto_of_cauchy_inMeasure
    (f : ℕ → α → E) (g : α → E)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hmeasure : TendstoInMeasure μ f atTop g)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ,
      ∀ n, N ≤ n → ∀ m, N ≤ m → eLpNorm (f n - f m) p μ ≤ ε) :
    Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  obtain ⟨ns, hns, hpoint⟩ := hmeasure.exists_seq_tendsto_ae
  have hg : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => hf (ns n)) hpoint
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hbound : ∀ᶠ m : ℕ in atTop, eLpNorm (f n - f (ns m)) p μ ≤ ε := by
    filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop N)] with m hm
    exact hN n hn (ns m) hm
  apply Lp.eLpNorm_le_of_ae_tendsto hbound (fun m => (hf n).sub (hf (ns m))) ((hf n).sub hg)
  filter_upwards [hpoint] with x hx
  exact tendsto_const_nhds.sub hx

/-- A finite constant and one error sequence tending to zero suffice for
the preceding Cauchy condition. The supplied limit remains the same g. -/
theorem nativeLp_tendsto_of_uniform_error_control
    (f : ℕ → α → E) (g : α → E)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hmeasure : TendstoInMeasure μ f atTop g)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (error : ℕ → ℝ≥0∞)
    (herror : Tendsto error atTop (𝓝 0))
    (hbound : ∀ n m, eLpNorm (f n - f m) p μ ≤ B * (error n + error m)) :
    Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun n => B * error n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul herror (Or.inr hB)
  apply nativeLp_tendsto_of_cauchy_inMeasure μ p f g hf hmeasure
  intro ε hε
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hsmall) (ε / 2)
    (ENNReal.div_pos hε.ne' (by norm_num))
  refine ⟨N, fun n hn m hm => (hbound n m).trans ?_⟩
  rw [mul_add]
  exact (add_le_add (hN n hn) (hN m hm)).trans_eq (ENNReal.add_halves ε)

/-- The already identified same limit belongs to Lp once each actual
approximant does; no existence premise on an alternative limit is used. -/
theorem nativeMemLp_of_uniform_error_control
    (hp : 1 ≤ p) (f : ℕ → α → E) (g : α → E)
    (hf : ∀ n, MemLp (f n) p μ) (hmeasure : TendstoInMeasure μ f atTop g)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (error : ℕ → ℝ≥0∞)
    (herror : Tendsto error atTop (𝓝 0))
    (hbound : ∀ n m, eLpNorm (f n - f m) p μ ≤ B * (error n + error m)) :
    MemLp g p μ :=
  Lp.memLp_of_cauchy_tendsto hp hf g
    (nativeLp_tendsto_of_uniform_error_control μ p f g (fun n => (hf n).aestronglyMeasurable)
      hmeasure B hB error herror hbound)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
