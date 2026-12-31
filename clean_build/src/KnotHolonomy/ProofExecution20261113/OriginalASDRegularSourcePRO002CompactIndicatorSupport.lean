import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactIndicatorSupport

/-- A compact operator cannot fix an L2 unit sequence that tends to zero a.e.
The proof uses an actual L2 convergent subsequence and its a.e. subsequence. -/
theorem compact_operator_cannot_fix_unit_sequence_ae_zero
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) (T : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    (hT : IsCompactOperator (T : Lp E 2 μ → Lp E 2 μ))
    (u : ℕ → Lp E 2 μ) (hfix : ∀ n, T (u n) = u n)
    (hunit : ∀ n, ‖u n‖ = 1)
    (hzero : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 0)) : False := by
  obtain ⟨K, hK, hImage⟩ :=
    hT.image_closedBall_subset_compact (f := T.toLinearMap) 1
  have hmem (n : ℕ) : u n ∈ K := by
    apply hImage
    refine ⟨u n, ?_, hfix n⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, hunit] using (le_refl (1 : ℝ))
  obtain ⟨f, _hf, φ, hφ, hconv⟩ := hK.tendsto_subseq hmem
  obtain ⟨ψ, hψ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  have hfzero : f = 0 := by
    apply Lp.ext
    filter_upwards [hae, hzero, Lp.coeFn_zero E 2 μ] with x hx hz h0
    have hz' := (hz.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
    have he : f x = 0 := tendsto_nhds_unique hx hz'
    exact he.trans h0.symm
  have hnorm := hconv.norm
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, hunit, hfzero, norm_zero] using hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hone)

/-- On a second countable metric measure space with null singletons, a compact
operator cannot fix all L2 fields supported in a positive-measure measurable
set. This is a genuine measure-specific obstruction, without a claim that null
singletons alone imply atomlessness on arbitrary measurable spaces. -/
theorem compact_operator_fixing_supported_fields_forces_null_set
    {α E : Type*} [MetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (μ : Measure α) [SigmaFinite μ] [NullSingletonClass μ]
    (A : Set α) (hA : MeasurableSet A)
    (T : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    (hT : IsCompactOperator (T : Lp E 2 μ → Lp E 2 μ))
    (hfix : ∀ f : Lp E 2 μ, (∀ᵐ x ∂μ, x ∉ A → f x = 0) → T f = f) :
    μ A = 0 := by
  classical
  by_contra hnonzero
  have hpos : 0 < μ A := bot_lt_iff_ne_bot.mpr hnonzero
  obtain ⟨x, _hxA, hx⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hnonzero
  have hBalls (n : ℕ) : 0 < μ (A ∩ Metric.ball x (1 / ((n : ℝ) + 1))) := by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact hx _ (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hp)))
  have hFinite (n : ℕ) : ∃ B : Set α, MeasurableSet B ∧
      B ⊆ A ∩ Metric.ball x (1 / ((n : ℝ) + 1)) ∧ 0 < μ B ∧ μ B < ∞ :=
    Measure.exists_subset_measure_lt_top (hA.inter Metric.isOpen_ball.measurableSet) (hBalls n)
  choose B hBM hBS hBP hBF using hFinite
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let g (n : ℕ) : Lp E 2 μ := indicatorConstLp 2 (hBM n) (hBF n).ne e
  have hgread (n : ℕ) : (fun z => g n z) =ᵐ[μ] (B n).indicator (fun _ => e) :=
    indicatorConstLp_coeFn
  have hg (n : ℕ) : g n ≠ 0 := by
    intro h
    have hnot : ∀ᵐ z ∂μ, z ∉ B n := by
      filter_upwards [hgread n, Lp.coeFn_zero E 2 μ] with z hz h0
      intro hzin
      have hz' : (0 : E) = e := by
        calc
          (0 : E) = (0 : Lp E 2 μ) z := h0.symm
          _ = g n z := by rw [h]
          _ = e := by simpa only [Set.indicator_of_mem hzin] using hz
      exact he hz'.symm
    have hnull : μ (B n) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnot
    exact (hBP n).ne' hnull
  let u (n : ℕ) : Lp E 2 μ := (‖g n‖⁻¹ : ℝ) • g n
  have hunit (n : ℕ) : ‖u n‖ = 1 := by
    change ‖(‖g n‖⁻¹ : ℝ) • g n‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg n))]
  have hread (n : ℕ) : (fun z => u n z) =ᵐ[μ]
      fun z => (‖g n‖⁻¹ : ℝ) • (B n).indicator (fun _ => e) z := by
    filter_upwards [Lp.coeFn_smul (‖g n‖⁻¹ : ℝ) (g n), hgread n] with z hu hgz
    exact hu.trans (congrArg (fun v : E => (‖g n‖⁻¹ : ℝ) • v) hgz)
  have hTu (n : ℕ) : T (u n) = u n := by
    apply hfix
    filter_upwards [hread n] with z hz
    intro hzA
    have hzB : z ∉ B n := fun h => hzA (hBS n h).1
    simpa only [Set.indicator_of_notMem hzB, smul_zero] using hz
  have hZero : ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hread, μ.ae_ne x] with z hz hzx
    have hr : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < dist z x :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (dist_pos.mpr hzx))
    have heq : (fun n => u n z) =ᶠ[atTop] fun _ => (0 : E) := by
      filter_upwards [hr] with n hn
      have hzB : z ∉ B n := by
        intro h
        exact (lt_asymm hn) (Metric.mem_ball.mp (hBS n h).2)
      simpa only [Set.indicator_of_notMem hzB, smul_zero] using hz n
    exact tendsto_const_nhds.congr' heq.symm
  exact compact_operator_cannot_fix_unit_sequence_ae_zero μ T hT u hTu hunit hZero

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactIndicatorSupport
