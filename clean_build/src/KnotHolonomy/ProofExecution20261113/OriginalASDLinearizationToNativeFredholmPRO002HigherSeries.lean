/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.Analysis.Normed.Operator.Banach

/-!
The following two proofs are copied, with local declaration names, from the fixed
Mathlib source at commit c55e6e786f49471c72fbddbec5415808896aec1e.
That source's InfiniteSum object is not in the immutable input manifest.
Source SHA-256: 0582d8e79c33b3f292404e288bf59e7d483b47fbb21037e0010818b56999e3a6
-/
noncomputable section
open Finset Filter MeasureTheory MeasureTheory.Lp
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

variable {X E : Type*} {_ : MeasurableSpace X} {μ : Measure X} [NormedAddCommGroup E]

/-- If a series of functions has summable `L^p` norms for some `1 ≤ p`, then the norms are ae
pointwise summable. -/
theorem pro002_summable_norm_of_tsum_eLpNorm_ne_top {ι : Type*} [Countable ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ι → X → E} (h'f : ∑' n, eLpNorm (f n) p μ ≠ ∞) :
    ∀ᵐ a ∂μ, Summable (fun n ↦ ‖f n a‖) := by
  have hf n : AEStronglyMeasurable (f n) μ := by
    contrapose h'f
    apply top_le_iff.1
    have : eLpNorm (f n) p μ = ∞ := eLpNorm_of_not_aestronglyMeasurable h'f
    rw [← this]
    exact ENNReal.le_tsum (f := fun i ↦ eLpNorm (f i) p μ) _
  suffices H : ∀ᵐ a ∂μ, ∑' n, ‖f n a‖ₑ < ∞ by
    filter_upwards [H] with x hx using tsum_enorm_ne_top_iff_summable_norm.1 hx.ne
  -- the result is straightforward in `L^∞`.
  rcases eq_top_or_lt_top p with rfl | h'p
  · have : ∀ᵐ x ∂μ, ∀ n, ‖f n x‖ₑ ≤ eLpNorm (f n) ∞ μ := ae_all_iff.2 fun n ↦ by
      filter_upwards [ae_le_eLpNormEssSup (f := f n) (μ := μ)] with x hx
      exact hx.trans eLpNormEssSup_le_eLpNorm_top
    filter_upwards [this] with x hx
    apply lt_of_le_of_lt ?_ h'f.lt_top
    gcongr with i
    exact hx i
  /- Let us now consider `p < ∞`. In a measurable set `s` of finite measure, the `L^1` norm is
  controlled by a multiple of the `L^p` norm, so the `L^1` norms are summable, i.e.,
  `∫ x ∈ s, ∑ ‖f n x‖ₑ ∂μ < ∞`. This forces the sum to be finite ae. -/
  have A (s : Set X) (hs : MeasurableSet s) (h's : μ s ≠ ∞) :
      ∀ᵐ x ∂μ, x ∈ s → ∑' n, ‖f n x‖ₑ < ∞ := by
    rw [← ae_restrict_iff' hs]
    apply ae_lt_top' (AEMeasurable.tsum (fun i ↦ (hf i).restrict.enorm))
    rw [lintegral_tsum (fun i ↦ (hf i).restrict.enorm)]
    apply ne_of_lt
    have : ∑' n, eLpNorm (f n) p (μ.restrict s) *
        (μ.restrict s) Set.univ ^ (1 / ENNReal.toReal 1 - 1 / p.toReal) < ∞ := by
      rw [ENNReal.tsum_mul_right]
      apply ENNReal.mul_lt_top ?_ ?_
      · apply lt_of_le_of_lt ?_ h'f.lt_top
        gcongr
        exact Measure.restrict_le_self
      · simp only [MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, ENNReal.toReal_one,
          ne_eq, one_ne_zero, not_false_eq_true, div_self, one_div]
        apply ENNReal.rpow_lt_top_of_nonneg _ h's
        simp only [sub_nonneg]
        apply inv_le_one_of_one_le₀
        rw [← ENNReal.ofReal_le_iff_le_toReal h'p.ne]
        simpa
    apply lt_of_le_of_lt ?_ this
    gcongr with i
    rw [← eLpNorm_one_eq_lintegral_enorm (hf i).restrict]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp zero_lt_one
  /- We wish now to reduce to finite measure sets to apply the above. The function `f n` in `L^p`
  has a sigma-finite support, that we denote by `s n`. -/
  have B n : ∃ s, MeasurableSet s ∧ (f n =ᵐ[μ.restrict sᶜ] 0) ∧ SigmaFinite (μ.restrict s) := by
    apply AEFinStronglyMeasurable.exists_set_sigmaFinite
    have : MemLp (f n) p μ := by
      simpa [MemLp, hf] using lt_of_le_of_lt (ENNReal.le_tsum n) h'f.lt_top
    exact this.aefinStronglyMeasurable (zero_lt_one.trans_le hp).ne' h'p.ne
  choose! s s_meas hs h's using B
  /- Covering `s n` by countably many sets of finite measure, we deduce using the above that
  the series of norms is ae finite on `s n`. -/
  have C : ∀ᵐ x ∂μ, ∀ n, x ∈ s n → ∑' n, ‖f n x‖ₑ < ∞ := by
    apply ae_all_iff.2 (fun n ↦ ?_)
    have : ∀ᵐ x ∂μ, ∀ i, x ∈ s n ∩ spanningSets (μ.restrict (s n)) i → ∑' n, ‖f n x‖ₑ < ∞ := by
      apply ae_all_iff.2 (fun i ↦ ?_)
      apply A _ ((s_meas n).inter (measurableSet_spanningSets _ _))
      rw [Set.inter_comm, ← Measure.restrict_apply' (s_meas n)]
      exact (measure_spanningSets_lt_top _ _).ne
    filter_upwards [this] with x hx h'x
    obtain ⟨i, hi⟩ : ∃ i, x ∈ spanningSets (μ.restrict (s n)) i := ⟨_, mem_spanningSetsIndex _ _⟩
    exact hx i ⟨h'x, hi⟩
  /- Finally, we get the result in `⋃ n, s n`. Outside of this set, all the functions are ae
  zero, so the result is trivial there. -/
  have D : ∀ᵐ x ∂μ, ∀ n, x ∉ s n → f n x = 0 :=
    ae_all_iff.2 (fun n ↦ (ae_restrict_iff' (s_meas n).compl).1 (hs n))
  filter_upwards [C, D] with x hx h'x
  by_cases! h : ∃ n, x ∈ s n
  · rcases h with ⟨n, hn⟩
    exact hx n hn
  · have E n : f n x = 0 := h'x n (h n)
    simp [E]



theorem pro002_hasSum_coeFn_tsum_nat {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    [CompleteSpace E] {f : ℕ → Lp E p μ} (hf : ∑' n, ‖f n‖ₑ ≠ ∞) :
    ∀ᵐ a ∂μ, HasSum (fun n ↦ f n a) (⇑(∑' n, f n) a) := by
  have A : ∀ᵐ a ∂μ, Summable (fun n ↦ ‖f n a‖) := by
    apply pro002_summable_norm_of_tsum_eLpNorm_ne_top hp.out
    simpa [enorm_def] using hf
  have B : ∀ᵐ x ∂μ, ∀ n, ⇑(∑ i ∈ range n, f i) x = ∑ i ∈ range n, f i x := by
    rw [ae_all_iff]
    exact fun i ↦ coeFn_fun_finsetSum _ _
  obtain ⟨ns, hns, nslim⟩ : ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
      Tendsto (fun i ↦ (∑ j ∈ range (ns i), f j : Lp E p μ) x) atTop (𝓝 ((∑' n, f n) x)) := by
    have : Tendsto (fun i ↦ (∑ j ∈ range i, f j)) atTop (𝓝 (∑' n, f n)) :=
      Summable.tendsto_sum_tsum_nat (Summable.of_enorm hf)
    exact (tendstoInMeasure_of_tendsto_Lp this).exists_seq_tendsto_ae
  filter_upwards [A, B, nslim] with x S h'x h''x
  apply hasSum_of_subseq_of_summable S (tendsto_finset_range.comp hns.tendsto_atTop)
  simpa only [h'x, Function.comp] using h''x


/-- The same norm-summable family has the same pointwise a.e. sum. -/
theorem pro002_coeFn_tsum_nat {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [CompleteSpace E] {f : ℕ → Lp E p μ} (hf : Summable (fun n => ‖f n‖)) :
    (fun x => (∑' n, f n) x) =ᵐ[μ] fun x => ∑' n, f n x := by
  have h := pro002_hasSum_coeFn_tsum_nat
    (tsum_enorm_ne_top_iff_summable_norm.mpr hf)
  filter_upwards [h] with x hx using hx.tsum_eq.symm

/-- Applying the exact summed operator to a vector preserves the original body
family a.e.; the countable null set is handled explicitly. -/
theorem pro002_same_operator_sum_has_the_same_ae_body
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℝ E] [CompleteSpace E]
    (Omega : ℕ → V →L[ℝ] Lp E 2 μ)
    (body : ℕ → V → X → E)
    (hOmega : ∀ j x, (fun p => Omega j x p) =ᵐ[μ] body j x)
    (hsum : Summable (fun j => ‖Omega j‖)) (x : V) :
    (fun p => (∑' j, Omega j) x p) =ᵐ[μ] fun p => ∑' j, body j x p := by
  have hs : Summable Omega := hsum.of_norm
  have heval := (ContinuousLinearMap.apply ℝ (Lp E 2 μ) x).hasSum hs.hasSum
  have hnorm : Summable (fun j => ‖Omega j x‖) := by
    apply (hsum.mul_right ‖x‖).of_nonneg_of_le (fun j => norm_nonneg _)
    exact fun j => (Omega j).le_opNorm x
  have hpoint := pro002_coeFn_tsum_nat hnorm
  have hall : ∀ᵐ p ∂μ, ∀ j, Omega j x p = body j x p :=
    ae_all_iff.mpr (fun j => hOmega j x)
  have heq : (∑' j, Omega j) x = ∑' j, Omega j x := heval.tsum_eq.symm
  rw [heq]
  filter_upwards [hpoint, hall] with p hp hb
  rw [hp]
  exact tsum_congr hb

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
