import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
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
open Set Filter Function MeasureTheory
open scoped _root_.Topology ENNReal NNReal BigOperators Classical
set_option maxHeartbeats 1200000000
set_option maxRecDepth 136000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteSquareIntegrableSlotLimitsControlTheActualReadoutAndItsFullCauchyCriterion

universe u

theorem one_local_measure_domination_lifts_all_finite_slot_estimates_to_the_metric_cauchy_and_strong_tests :
  ∀ {Z : Type} [MeasurableSpace Z] {P : Type u} [MeasurableSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {ι : Type} [Fintype ι] (μ : Measure Z) (ν : Measure P) (π : Z → P)
    (a : ℕ → P → E) (b : ι → ℕ → Z → F),
    AEMeasurable π μ → (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ν ≤ c • Measure.map π μ) →
    (∀ n, AEStronglyMeasurable (a n) (Measure.map π μ)) →
    (∀ i n, MemLp (b i n) 2 μ) →
    (∀ i, ∃ u : Z → F, MemLp u 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => b i n z - u z) 2 μ) atTop (𝓝 0)) →
    ∀ C : ℝ, 0 < C →
      (∀ n, ∀ᵐ z ∂μ, ‖a n (π z)‖ ≤ C * ∑ i, ‖b i n z‖) →
      (∀ m n, ∀ᵐ z ∂μ, ‖a m (π z) - a n (π z)‖ ≤ C * ∑ i, ‖b i m z - b i n z‖) →
      (∀ n, MemLp (a n) 2 ν) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        eLpNorm (fun y => a m y - a n y) 2 ν < ENNReal.ofReal ε) ∧
      ∀ (t : P → E), AEStronglyMeasurable t (Measure.map π μ) →
        (∀ᵐ z ∂μ, Tendsto (fun n => a n (π z)) atTop (𝓝 (t (π z)))) →
        MemLp t 2 ν ∧
          Tendsto (fun n => eLpNorm (fun y => a n y - t y) 2 ν) atTop (𝓝 0) := by
  intro Z _ P _ E F _ _ ι _ μ ν π a b hπ hdom ha hb hu C _ hsize hdiff
  obtain ⟨c, hc, hν⟩ := hdom
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let d := c ^ (1 / (2 : ℝ≥0∞)).toReal
  have hd : d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc
  have transfer (f : P → E) (hf : AEStronglyMeasurable f (Measure.map π μ)) :
      eLpNorm f 2 ν ≤ d * eLpNorm (f ∘ π) 2 μ := by
    refine (eLpNorm_mono_measure f hν).trans ?_
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
      eLpNorm_map_measure hf hπ]
    exact le_rfl
  let K := d * ‖C‖ₑ
  have hK : K < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hd) (show ‖C‖ₑ < ⊤ from enorm_lt_top)
  have estimate (f : Z → E) (hf : AEStronglyMeasurable f μ)
      (g : ι → Z → F) (hg : ∀ i, MemLp (g i) 2 μ)
      (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ C * ∑ i, ‖g i z‖) :
      eLpNorm f 2 μ ≤ ‖C‖ₑ * ∑ i, eLpNorm (g i) 2 μ := by
    let v : ι → Z → ℝ := fun i z => ‖g i z‖
    calc
      _ ≤ eLpNorm (C • ∑ i, v i) 2 μ := by
        apply eLpNorm_mono_ae_real hf
        filter_upwards [h] with z hz
        simpa only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, v] using hz
      _ ≤ ‖C‖ₑ * eLpNorm (∑ i, v i) 2 μ := eLpNorm_const_smul_le
      _ ≤ ‖C‖ₑ * ∑ i, eLpNorm (v i) 2 μ :=
        mul_le_mul_right (eLpNorm_sum_le hp) _
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hg i).aestronglyMeasurable
  have haμ (n : ℕ) := (ha n).comp_aemeasurable hπ
  have hmem (n : ℕ) : MemLp (a n) 2 ν := by
    rw [memLp_iff]
    refine (transfer _ (ha n)).trans_lt ?_
    refine ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hd) ?_
    refine (estimate _ (haμ n) (fun i => b i n) (fun i => hb i n) (hsize n)).trans_lt ?_
    exact ENNReal.mul_lt_top (show ‖C‖ₑ < ⊤ from enorm_lt_top) (ENNReal.sum_lt_top.mpr fun i _ => hb i n)
  choose w _hw hw using hu
  let err : ι → ℕ → ℝ≥0∞ := fun i n => eLpNorm (b i n - w i) 2 μ
  let S : ℕ → ℝ≥0∞ := fun n => ∑ i, err i n
  have hS : Tendsto S atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := err) (a := fun _ => (0 : ℝ≥0∞)) Finset.univ
        (fun i _ => hw i))
  have small (k : ℝ≥0∞) (hk : k ≠ ⊤) (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, k * (S m + S n) < ε := by
    have ht : Tendsto (fun n => k * (S n + S n)) atTop (𝓝 0) := by
      simpa only [zero_add, mul_zero] using
        ENNReal.Tendsto.const_mul (hS.add hS) (Or.inr hk)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total (S m) (S n) with h | h
    · exact (mul_le_mul_right (add_le_add h (le_refl (S n))) k).trans_lt (hN n hn)
    · exact (mul_le_mul_right (add_le_add (le_refl (S m)) h) k).trans_lt (hN m hm)
  have pair (m n : ℕ) :
      eLpNorm ((a m ∘ π) - (a n ∘ π)) 2 μ ≤ ‖C‖ₑ * (S m + S n) := by
    refine (estimate _ ((haμ m).sub (haμ n)) (fun i => b i m - b i n)
      (fun i => (hb i m).sub (hb i n)) (hdiff m n)).trans ?_
    unfold S
    rw [← Finset.sum_add_distrib]
    refine mul_le_mul_right ?_ _
    apply Finset.sum_le_sum
    intro i _
    have he : b i m - b i n = (b i m - w i) - (b i n - w i) := by abel
    rw [he]
    exact eLpNorm_sub_le hp
  refine ⟨hmem, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := small K hK.ne _ (ENNReal.ofReal_pos.mpr hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    refine (transfer _ ((ha m).sub (ha n))).trans_lt ?_
    have h := hN m hm n hn
    unfold K at h
    rw [mul_assoc] at h
    exact lt_of_le_of_lt (mul_le_mul_right (pair m n) d) h
  · intro t ht hlim
    have hconv : Tendsto (fun m => eLpNorm ((a m ∘ π) - (t ∘ π)) 2 μ) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      obtain ⟨N, hN⟩ := small ‖C‖ₑ (show ‖C‖ₑ < ⊤ from enorm_lt_top).ne ε hε
      refine ⟨N, fun m hm => ?_⟩
      refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
        (fun n => (haμ m).sub (haμ n)) ((a m ∘ π) - (t ∘ π))
        ((haμ m).sub (ht.comp_aemeasurable hπ)) ?_).trans ?_
      · exact hlim.mono fun z hz => tendsto_const_nhds.sub hz
      · apply liminf_le_of_frequently_le'
        exact ((eventually_ge_atTop N).mono fun n hn =>
          (pair m n).trans (hN m hm n hn).le).frequently
    have hfinal : Tendsto (fun n => eLpNorm (a n - t) 2 ν) atTop (𝓝 0) := by
      have hscaled : Tendsto (fun n => d * eLpNorm ((a n ∘ π) - (t ∘ π)) 2 μ)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hd)
      rw [ENNReal.tendsto_atTop_zero] at hscaled ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hscaled ε hε
      exact ⟨N, fun n hn => (transfer _ ((ha n).sub ht)).trans (hN n hn)⟩
    exact ⟨Lp.memLp_of_cauchy_tendsto hp hmem t hfinal, hfinal⟩

end KnotHolonomy.ProofExecution20261113.OriginalFiniteSquareIntegrableSlotLimitsControlTheActualReadoutAndItsFullCauchyCriterion
