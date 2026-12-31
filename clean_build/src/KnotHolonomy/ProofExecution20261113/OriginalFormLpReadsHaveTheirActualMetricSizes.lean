import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalFormLpReadsHaveTheirActualMetricSizes

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V Gram metricOneSquare metricTwoSquare)

def physicalOneSize (H : Gram) (a : Fin 4 → V) : ℝ :=
  Real.sqrt (metricOneSquare H a)

def physicalTwoSize (H : Gram) (F : Fin 4 → Fin 4 → V) : ℝ :=
  Real.sqrt (metricTwoSquare H F)


open scoped InnerProductSpace
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateOneSquare coordinateTwoSquare)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 140000

private theorem squares_le_sum_squared {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (hn : ∀ i, 0 ≤ b i) :
    (∑ i, (b i) ^ 2) ≤ (∑ i, b i) ^ 2 := by
  have hs (i : ι) : b i ≤ ∑ j, b j :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i, b i * (∑ j, b j) := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hs i) (hn i)
    _ = _ := by rw [← Finset.sum_mul, pow_two]

private theorem sqrt_bounds {ι : Type*} [Fintype ι]
    (a : ι → V) (m : ℝ)
    (hm₁ : (1 / 4 : ℝ) * ∑ i, ‖a i‖ ^ 2 ≤ m)
    (hm₂ : m ≤ 4 * ∑ i, ‖a i‖ ^ 2) :
    (∀ i, ‖a i‖ ≤ 2 * Real.sqrt m) ∧ Real.sqrt m ≤ 2 * ∑ i, ‖a i‖ := by
  have hsq : 0 ≤ ∑ i, ‖a i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ m := (mul_nonneg (by norm_num) hsq).trans hm₁
  constructor
  · intro i
    have hi : ‖a i‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ i)
    apply (sq_le_sq₀ (norm_nonneg (a i)) (mul_nonneg (by norm_num) (Real.sqrt_nonneg m))).1
    rw [mul_pow, Real.sq_sqrt hm]
    nlinarith only [hi, hm₁]
  · have hs := squares_le_sum_squared (fun i => ‖a i‖) (fun i => norm_nonneg (a i))
    have ht : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    apply (sq_le_sq₀ (Real.sqrt_nonneg m) (mul_nonneg (by norm_num) ht)).1
    rw [mul_pow, Real.sq_sqrt hm]
    nlinarith only [hs, hm₂]

private theorem read_inner_aemeasurable {μ : Measure E4} {p : ℝ≥0∞}
    (u v : Lp V p μ) : AEMeasurable (fun x => inner ℝ (u x) (v x)) μ :=
  ((Lp.aestronglyMeasurable u).inner (𝕜 := ℝ) (Lp.aestronglyMeasurable v)).aemeasurable

private theorem lp_size_from_scalar_bounds {ι : Type*} [Fintype ι]
    {μ : Measure E4} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : ι → Lp V p μ) (g : E4 → ℝ) (hg : AEMeasurable g μ)
    (hUpper : ∀ᵐ x ∂μ, ‖g x‖ ≤ 2 * ∑ i, ‖a i x‖)
    (hLower : ∀ᵐ x ∂μ, ∀ i, ‖a i x‖ ≤ 2 * ‖g x‖) :
    ∃ f : Lp ℝ p μ, (fun x : E4 => f x) =ᵐ[μ] g ∧
      (∀ i, ‖a i‖ ≤ 2 * ‖f‖) ∧ ‖f‖ ≤ 2 * ∑ i, ‖a i‖ := by
  let slot (i : ι) : Lp ℝ p μ :=
    ((Lp.memLp (a i)).norm).toLp (fun x => ‖a i x‖)
  have hSlot (i : ι) : (fun x : E4 => slot i x) =ᵐ[μ] fun x => ‖a i x‖ :=
    ((Lp.memLp (a i)).norm).coeFn_toLp
  have hSlotNorm (i : ι) : ‖slot i‖ = ‖a i‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hSlot i),
      eLpNorm_norm _ (Lp.aestronglyMeasurable (a i))]
  let s : Lp ℝ p μ := ∑ i, slot i
  have hall : ∀ᵐ x ∂μ, ∀ i, slot i x = ‖a i x‖ := Filter.eventually_all.2 hSlot
  have hSum : (fun x : E4 => s x) =ᵐ[μ] fun x => ∑ i, ‖a i x‖ := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ slot, hall] with x hx h
    change (∑ i, slot i) x = _
    rw [hx]
    simp only [Finset.sum_apply, h]
  have hDom : ∀ᵐ x ∂μ, ‖g x‖ ≤ 2 * ‖s x‖ := by
    filter_upwards [hUpper, hSum] with x hu hs
    rw [hs, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (a i x))]
    exact hu
  have hm : MemLp g p μ := (Lp.memLp s).of_le_mul hg.aestronglyMeasurable hDom
  let f := hm.toLp g
  have hf : (fun x : E4 => f x) =ᵐ[μ] g := hm.coeFn_toLp
  refine ⟨f, hf, ?_, ?_⟩
  · intro i
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hLower, hf] with x h hx
    rw [hx]
    exact h i
  · have hfs : ‖f‖ ≤ 2 * ‖s‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hDom, hf] with x h hx
      rw [hx]
      exact h
    have hsnorm : ‖s‖ ≤ ∑ i, ‖a i‖ := by
      calc
        _ ≤ ∑ i, ‖slot i‖ := norm_sum_le Finset.univ slot
        _ = _ := Finset.sum_congr rfl (fun i _ => hSlotNorm i)
    exact hfs.trans (mul_le_mul_of_nonneg_left hsnorm (by norm_num))




theorem the_same_actual_metric_one_form_has_its_lp_size :
  ∀ (μ : Measure E4) (H : E4 → Gram) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    (∀ i j : Fin 4, AEMeasurable (fun x => H x i j) μ) →
    (∀ᵐ x ∂μ, ∀ i j : Fin 4, |(H x - 1) i j| ≤ (1 / 128 : ℝ)) →
    ∀ a : Fin 4 → Lp V p μ,
      ∃ f : Lp ℝ p μ,
        ((fun x : E4 => f x) =ᵐ[μ] fun x => physicalOneSize (H x) (fun i => a i x)) ∧
        ‖a‖ ≤ 2 * ‖f‖ ∧ ‖f‖ ≤ 8 * ‖a‖ := by
  intro μ H p _ hH hClose a
  let g (x : E4) := physicalOneSize (H x) (fun i => a i x)
  have hg : AEMeasurable g μ := by
    apply AEMeasurable.sqrt
    apply Finset.aemeasurable_fun_sum
    intro i _
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (hH i j).mul (read_inner_aemeasurable (a i) (a j))
  have hBound : ∀ᵐ x ∂μ, (∀ i, ‖a i x‖ ≤ 2 * ‖g x‖) ∧
      ‖g x‖ ≤ 2 * ∑ i, ‖a i x‖ := by
    filter_upwards [hClose] with x hx
    let A (i : Fin 4) := a i x
    let m := metricOneSquare (H x) A
    have hSq := (KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.the_actual_inverse_gram_perturbs_its_original_form_fiber_norms (H x) (1 / 128) (by norm_num) hx).1 A
    have hS : 0 ≤ ∑ i, ‖A i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨hLo,hHi⟩ := abs_le.mp hSq
    change -(4 * (1 / 128 : ℝ) * ∑ i, ‖A i‖ ^ 2) ≤ m - ∑ i, ‖A i‖ ^ 2 at hLo
    change m - ∑ i, ‖A i‖ ^ 2 ≤ 4 * (1 / 128 : ℝ) * ∑ i, ‖A i‖ ^ 2 at hHi
    have h := sqrt_bounds A m (by linarith only [hLo,hS]) (by linarith only [hHi,hS])
    have hAbs : ‖g x‖ = Real.sqrt m := Real.norm_of_nonneg (Real.sqrt_nonneg m)
    rw [hAbs]
    exact h
  obtain ⟨f, hRead, hl, hu⟩ :=
    lp_size_from_scalar_bounds a g hg (hBound.mono fun _ h => h.2) (hBound.mono fun _ h => h.1)
  have hPos : 0 ≤ 2 * ‖f‖ := by positivity
  refine ⟨f, hRead, (pi_norm_le_iff_of_nonneg hPos).2 hl, hu.trans ?_⟩
  calc
    _ ≤ 2 * ∑ _ : Fin 4, ‖a‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => norm_le_pi_norm a i) (by norm_num)
    _ = _ := by
      norm_num [Finset.sum_const]
      ring


theorem the_same_actual_metric_two_form_has_its_lp_size :
  ∀ (μ : Measure E4) (H : E4 → Gram) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    (∀ i j : Fin 4, AEMeasurable (fun x => H x i j) μ) →
    (∀ᵐ x ∂μ, ∀ i j : Fin 4, |(H x - 1) i j| ≤ (1 / 128 : ℝ)) →
    ∀ F : Fin 4 → Fin 4 → Lp V p μ,
      ∃ f : Lp ℝ p μ,
        ((fun x : E4 => f x) =ᵐ[μ] fun x => physicalTwoSize (H x) (fun i j => F i j x)) ∧
        ‖F‖ ≤ 2 * ‖f‖ ∧ ‖f‖ ≤ 32 * ‖F‖ := by
  intro μ H p _ hH hClose F
  let a (ij : Fin 4 × Fin 4) := F ij.1 ij.2
  let g (x : E4) := physicalTwoSize (H x) (fun i j => F i j x)
  have hg : AEMeasurable g μ := by
    apply AEMeasurable.sqrt
    apply AEMeasurable.const_mul
    apply Finset.aemeasurable_fun_sum
    intro i _
    apply Finset.aemeasurable_fun_sum
    intro j _
    apply Finset.aemeasurable_fun_sum
    intro k _
    apply Finset.aemeasurable_fun_sum
    intro l _
    exact ((hH i k).mul (hH j l)).mul (read_inner_aemeasurable (F i j) (F k l))
  have hBound : ∀ᵐ x ∂μ, (∀ ij, ‖a ij x‖ ≤ 2 * ‖g x‖) ∧
      ‖g x‖ ≤ 2 * ∑ ij, ‖a ij x‖ := by
    filter_upwards [hClose] with x hx
    let A (ij : Fin 4 × Fin 4) := a ij x
    let m := metricTwoSquare (H x) (fun i j => F i j x)
    let s := ∑ ij, ‖A ij‖ ^ 2
    have hSq := (KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.the_actual_inverse_gram_perturbs_its_original_form_fiber_norms (H x) (1 / 128) (by norm_num) hx).2 (fun i j => F i j x)
    have hCoord : coordinateTwoSquare (fun i j => F i j x) = (1 / 2 : ℝ) * s := by
      simp only [coordinateTwoSquare, s, A, a, Fintype.sum_prod_type]
    change |m - coordinateTwoSquare (fun i j => F i j x)| ≤ _ at hSq
    rw [hCoord] at hSq
    obtain ⟨hLo,hHi⟩ := abs_le.mp hSq
    have hS : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hLo' : (1 / 4 : ℝ) * s ≤ m := by linarith only [hLo,hS]
    have hHi' : m ≤ 4 * s := by linarith only [hHi,hS]
    have h := sqrt_bounds A m hLo' hHi'
    have hAbs : ‖g x‖ = Real.sqrt m := Real.norm_of_nonneg (Real.sqrt_nonneg m)
    rw [hAbs]
    exact h
  obtain ⟨f, hRead, hl, hu⟩ :=
    lp_size_from_scalar_bounds a g hg (hBound.mono fun _ h => h.2) (hBound.mono fun _ h => h.1)
  have hPos : 0 ≤ 2 * ‖f‖ := by positivity
  refine ⟨f, hRead, ?_, hu.trans ?_⟩
  · apply (pi_norm_le_iff_of_nonneg hPos).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hPos).2
    intro j
    exact hl (i,j)
  · have hSlot (ij : Fin 4 × Fin 4) : ‖a ij‖ ≤ ‖F‖ :=
      (norm_le_pi_norm (F ij.1) ij.2).trans (norm_le_pi_norm F ij.1)
    calc
      _ ≤ 2 * ∑ _ : Fin 4 × Fin 4, ‖F‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ => hSlot ij) (by norm_num)
      _ = _ := by
        norm_num [Finset.sum_const, Fintype.card_prod]
        ring

#print axioms the_same_actual_metric_one_form_has_its_lp_size
#print axioms the_same_actual_metric_two_form_has_its_lp_size

end KnotHolonomy.ProofExecution20261113.OriginalFormLpReadsHaveTheirActualMetricSizes
