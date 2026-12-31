import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound

noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/- Finite L2 native-jet tuple bound, using the already kernel-verified slot
bound. Source-only until included in its actual consumer gate. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound

universe u v

theorem same_finite_native_jetwise_bounds_control_the_whole_tuple
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {ι κ : Type v} [Fintype ι] [Fintype κ]
    {E : ι → Type v} {F : κ → Type v}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    (C : κ → ℝ) (hC : ∀ j, 0 ≤ C j) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (x : PiLp 2 (fun i => Lp (E i) 2 μ))
        (y : PiLp 2 (fun j => Lp (F j) 2 μ)),
        (∀ j, ∀ᵐ q ∂μ, ‖y j q‖ ≤ C j * ∑ i, ‖x i q‖) →
        ‖y‖ ≤ D * ‖x‖ := by
  classical
  let J (i : ι) : PiLp 2 (fun i => Lp (E i) 2 μ) →L[ℝ] Lp (E i) 2 μ :=
    PiLp.proj 2 (fun i => Lp (E i) 2 μ) i
  have hEach (j : κ) := same_finite_jet_reads_bound_an_actual_L2_row
    (V := F j) μ J (fun _ => C j) (fun _ => hC j)
  choose D hD hBound using hEach
  refine ⟨∑ j, D j, Finset.sum_nonneg (fun j _ => hD j), ?_⟩
  intro x y hRows
  have hSlot (j : κ) : ‖y j‖ ≤ D j * ‖x‖ := by
    apply hBound j x (y j)
    filter_upwards [hRows j] with q hq
    change ‖y j q‖ ≤ ∑ i, C j * ‖x i q‖
    simpa only [← Finset.mul_sum] using hq
  refine (same_finite_native_tuple_norm_le_sum y).trans ?_
  calc
    ∑ j, ‖y j‖ ≤ ∑ j, D j * ‖x‖ := Finset.sum_le_sum (fun j _ => hSlot j)
    _ = _ := (Finset.sum_mul _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound
