import KnotHolonomy.ContractRevision20261020.NativeLpCauchyLimit

/-! The actual Lp Cauchy sequence converges to the SAME function already
identified by one almost-everywhere subsequence. No new completion
representative is selected. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  (μ : Measure α) (p : ℝ≥0∞)

theorem nativeLp_tendsto_of_pair_cauchy_ae_subsequence
    (f : ℕ → α → E) (g : α → E)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hcauchy : Tendsto (fun N : ℕ × ℕ => eLpNorm (f N.1-f N.2) p μ) atTop (𝓝 0))
    (ns : ℕ → ℕ) (hns : StrictMono ns)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f (ns n) x) atTop (𝓝 (g x))) :
    Tendsto (fun n => eLpNorm (f n-g) p μ) atTop (𝓝 0) := by
  have hg : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => hf (ns n)) hpoint
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨N,hN⟩ := (ENNReal.tendsto_atTop_zero.mp hcauchy) ε hε
  refine ⟨max N.1 N.2,?_⟩
  intro n hn
  have hbound : ∀ᶠ m : ℕ in atTop, eLpNorm (f n-f (ns m)) p μ ≤ ε := by
    filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop N.2)] with m hm
    exact hN (n,ns m) ⟨(le_max_left _ _).trans hn,hm⟩
  apply Lp.eLpNorm_le_of_ae_tendsto hbound
    (fun m => (hf n).sub (hf (ns m))) ((hf n).sub hg)
  filter_upwards [hpoint] with x hx
  exact tendsto_const_nhds.sub hx

theorem nativeMemLp_of_pair_cauchy_ae_subsequence
    (hp : 1 ≤ p) (f : ℕ → α → E) (g : α → E)
    (hf : ∀ n, MemLp (f n) p μ)
    (hcauchy : Tendsto (fun N : ℕ × ℕ => eLpNorm (f N.1-f N.2) p μ) atTop (𝓝 0))
    (ns : ℕ → ℕ) (hns : StrictMono ns)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f (ns n) x) atTop (𝓝 (g x))) :
    MemLp g p μ :=
  Lp.memLp_of_cauchy_tendsto hp hf g
    (nativeLp_tendsto_of_pair_cauchy_ae_subsequence μ p f g
      (fun n => (hf n).aestronglyMeasurable) hcauchy ns hns hpoint)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
