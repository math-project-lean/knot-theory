import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002Tail
universe u v w z

/-- The contract's exact tail-small operator, composed with the exact source
value read, is compact once its physical bounded-slab reads are supplied by
Rellich. This does not replace that geometric supplier by a final hypothesis. -/
theorem actual_tail_small_operator_composed_with_local_rellich_is_compact
    {M : Type u} [MeasurableSpace M] (μ : Measure M)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type z} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (value : X →L[ℝ] Lp F 2 μ) (Zlin : Lp F 2 μ →L[ℝ] Y)
    (signedR : M → ℝ) (tailNorm : ℝ → ℝ)
    (hTail : Tendsto tailNorm atTop (𝓝 0))
    (hZ : ∀ R : ℝ, 0 < R → ∀ u : Lp F 2 μ,
      (∀ᵐ p ∂μ, |signedR p| ≤ R → u p = 0) → ‖Zlin u‖ ≤ tailNorm R * ‖u‖)
    (hRead : ∀ R : ℝ, 0 < R → ∃ JR : X →L[ℝ] Lp F 2 μ,
      IsCompactOperator (JR : X → Lp F 2 μ) ∧
      ∀ x, (fun p => JR x p) =ᵐ[μ] {p | |signedR p| ≤ R}.indicator (fun p => value x p)) :
    IsCompactOperator (Zlin.comp value : X → Y) := by
  classical
  choose JR hCompact hJR using fun n : ℕ => hRead (n + 1) (by positivity)
  let approx (n : ℕ) : X →L[ℝ] Y := Zlin.comp (JR n)
  have hc (n : ℕ) : IsCompactOperator (approx n : X → Y) :=
    (hCompact n).clm_comp Zlin
  have hbound (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (ht : tailNorm (n+1) ≤ δ) :
      ‖Zlin.comp value - approx n‖ ≤ δ * ‖value‖ := by
    apply (Zlin.comp value - approx n).opNorm_le_bound
      (mul_nonneg hδ (ContinuousLinearMap.opNorm_nonneg value))
    intro x
    have hOutside : ∀ᵐ p ∂μ, |signedR p| ≤ (n+1 : ℝ) → (value x - JR n x) p = 0 := by
      filter_upwards [hJR n x, Lp.coeFn_sub (value x) (JR n x)] with p h1 h2 hp
      rw [h2, Pi.sub_apply, h1, indicator_of_mem (show p ∈ {p | |signedR p| ≤ (n+1 : ℝ)} from hp), sub_self]
    have hRest : ‖value x - JR n x‖ ≤ ‖value x‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hJR n x, Lp.coeFn_sub (value x) (JR n x)] with p h1 h2
      rw [h2, Pi.sub_apply, h1]
      by_cases hp : |signedR p| ≤ (n+1 : ℝ)
      · rw [indicator_of_mem (show p ∈ {p | |signedR p| ≤ (n+1 : ℝ)} from hp), sub_self, norm_zero]
        exact norm_nonneg _
      · rw [indicator_of_notMem (show p ∉ {p | |signedR p| ≤ (n+1 : ℝ)} from hp), sub_zero]
    calc
      ‖(Zlin.comp value - approx n) x‖ = ‖Zlin (value x - JR n x)‖ := by
        simp only [approx, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      _ ≤ tailNorm (n+1) * ‖value x - JR n x‖ := hZ _ (by positivity) _ hOutside
      _ ≤ δ * ‖value x - JR n x‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ ≤ δ * ‖value x‖ := mul_le_mul_of_nonneg_left hRest hδ
      _ ≤ δ * (‖value‖ * ‖x‖) := mul_le_mul_of_nonneg_left (value.le_opNorm x) hδ
      _ = (δ * ‖value‖) * ‖x‖ := (mul_assoc _ _ _).symm
  have hlim : Tendsto approx atTop (𝓝 (Zlin.comp value)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let δ : ℝ := ε / (‖value‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨A, hA⟩ := eventually_atTop.mp (hTail.eventually (gt_mem_nhds hδ))
    obtain ⟨N, hN⟩ := exists_nat_ge A
    refine ⟨N, fun n hn => ?_⟩
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have ht : tailNorm (n+1) ≤ δ := (hA _ (by linarith)).le
    rw [dist_eq_norm, norm_sub_rev]
    refine (hbound n δ hδ.le ht).trans_lt ?_
    change ε / (‖value‖ + 1) * ‖value‖ < ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < ‖value‖ + 1)).mpr
    nlinarith
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hc)

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002Tail
