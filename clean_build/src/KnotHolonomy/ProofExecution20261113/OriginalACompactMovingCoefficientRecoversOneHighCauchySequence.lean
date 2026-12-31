import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Filter Set Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

namespace KnotHolonomy.ProofExecution20261113.OriginalACompactMovingCoefficientRecoversOneHighCauchySequence

universe u v w

section

variable {E : Type u} {Y : Type v} {F : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem recover_differences
    (S : E →L[ℝ] Y) (ι : E →L[ℝ] F) (A : ℝ)
    (hA : ∀ x, ‖x‖ ≤ A * (‖S x‖ + ‖ι x‖))
    (x : ℕ → E)
    (hs : CauchySeq (fun n => S (x n)))
    (hi : CauchySeq (fun n => ι (x n))) :
    CauchySeq x := by
  have h₁ := cauchySeq_iff_tendsto_dist_atTop_0.mp hs
  have h₂ := cauchySeq_iff_tendsto_dist_atTop_0.mp hi
  have hsum : Tendsto (fun p : ℕ × ℕ =>
      A * (dist (S (x p.1)) (S (x p.2)) +
        dist (ι (x p.1)) (ι (x p.2)))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (h₁.add h₂).const_mul A
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hsum
  intro p
  simpa only [dist_eq_norm, map_sub] using hA (x p.1 - x p.2)

private theorem normalized_failure
    (S : E →L[ℝ] Y) (ι : E →L[ℝ] F)
    (h : ¬ ∃ D : ℝ, 0 < D ∧ ∀ x, ‖x‖ ≤ D * (‖S x‖ + ‖ι x‖)) :
    ∃ x : ℕ → E, (∀ n, ‖x n‖ = 1) ∧
      Tendsto (fun n => S (x n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ι (x n)) atTop (𝓝 0) := by
  have small (n : ℕ) : ∃ y : E, ‖y‖ = 1 ∧
      ‖S y‖ + ‖ι y‖ ≤ 1 / ((n : ℝ) + 1) := by
    let D := (n : ℝ) + 1
    have hd : 0 < D := by unfold D; positivity
    have bad : ¬ ∀ x, ‖x‖ ≤ D * (‖S x‖ + ‖ι x‖) :=
      fun hall => h ⟨D, hd, hall⟩
    obtain ⟨x, hx⟩ := not_forall.mp bad
    have hf := lt_of_not_ge hx
    have hp : 0 < ‖x‖ :=
      lt_of_le_of_lt (mul_nonneg hd.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) hf
    have hscale : ‖(‖x‖ : ℝ)⁻¹‖ = ‖x‖⁻¹ :=
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le)
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, hscale, inv_mul_cancel₀ hp.ne']
    · rw [map_smul, map_smul, norm_smul, norm_smul, hscale, ← mul_add]
      apply (le_div_iff₀ hd).mpr
      rw [mul_assoc, mul_comm (‖S x‖ + ‖ι x‖)]
      exact (inv_mul_le_iff₀ hp).mpr (by simpa only [mul_one] using hf.le)
  let x := fun n => Classical.choose (small n)
  have hx (n : ℕ) : ‖x n‖ = 1 := (Classical.choose_spec (small n)).1
  have hsmall (n : ℕ) : ‖S (x n)‖ + ‖ι (x n)‖ ≤ 1 / ((n : ℝ) + 1) :=
    (Classical.choose_spec (small n)).2
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨x, hx, squeeze_zero_norm ?_ ht, squeeze_zero_norm ?_ ht⟩
  · intro n
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hsmall n)
  · intro n
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hsmall n)

private theorem fixed_compact_estimate [CompleteSpace E]
    (T : E →L[ℝ] Y) (ι : E →L[ℝ] F) (hi : Function.Injective ι)
    (A : ℝ) (hA : ∀ x, ‖x‖ ≤ A * (‖T x‖ + ‖ι x‖))
    (L : E →L[ℝ] Y) (hL : IsCompactOperator L) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, ‖x‖ ≤ D * (‖(T + L) x‖ + ‖ι x‖) := by
  by_contra h
  obtain ⟨x, hunit, hs, hz⟩ := normalized_failure (T + L) ι h
  have hk := IsCompactOperator.isCompact_closure_image_closedBall
    (f := L.toLinearMap) hL 1
  obtain ⟨y, _, φ, hφ, hy⟩ := hk.tendsto_subseq (x := fun n => L (x n))
    (fun n => subset_closure ⟨x n, by
      rw [Metric.mem_closedBall, dist_zero_right, hunit], rfl⟩)
  have ht : Tendsto (fun n => T (x (φ n))) atTop (𝓝 (0 - y)) := by
    simpa only [Function.comp_def, _root_.add_apply, add_sub_cancel_right]
      using (hs.comp hφ.tendsto_atTop).sub hy
  have hz' : Tendsto (fun n => ι (x (φ n))) atTop (𝓝 0) :=
    hz.comp hφ.tendsto_atTop
  have hc := recover_differences T ι A hA (fun n => x (φ n))
    ht.cauchySeq hz'.cauchySeq
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have hzero : a = 0 := hi ((tendsto_nhds_unique
    (ι.continuous.continuousAt.tendsto.comp ha) hz').trans (map_zero ι).symm)
  have hone : Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 1) := by
    simp only [hunit]
    exact tendsto_const_nhds
  have heq : ‖a‖ = 1 := tendsto_nhds_unique ha.norm hone
  rw [hzero, norm_zero] at heq
  exact zero_ne_one heq

private theorem moving_error
    (T : E →L[ℝ] Y) (ι : E →L[ℝ] F)
    (C : ℕ → E →L[ℝ] Y) (L : E →L[ℝ] Y)
    (hlim : Tendsto C atTop (𝓝 L))
    (D : ℝ) (hd : 0 < D)
    (hD : ∀ x, ‖x‖ ≤ D * (‖(T + L) x‖ + ‖ι x‖))
    (x : ℕ → E)
    (hi : CauchySeq (fun n => ι (x n)))
    (ht : CauchySeq (fun n => T (x n) + C n (x n))) :
    Tendsto (fun n => (L - C n) (x n)) atTop (𝓝 0) := by
  obtain ⟨I, hI⟩ := hi.isBounded_range.exists_norm_le
  obtain ⟨J, hJ⟩ := ht.isBounded_range.exists_norm_le
  have herr : Tendsto (fun n => ‖L - C n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L)).sub hlim).norm
  have hsmall : ∀ᶠ n in atTop, D * ‖L - C n‖ < 1 / 2 := by
    have hmul : Tendsto (fun n => D * ‖L - C n‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using herr.const_mul D
    exact hmul.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))
  let R := 2 * (D * (J + I))
  have hbound : ∀ᶠ n in atTop, ‖x n‖ ≤ R := by
    filter_upwards [hsmall] with n hn
    have hi' : ‖ι (x n)‖ ≤ I := hI _ ⟨n, rfl⟩
    have ht' : ‖T (x n) + C n (x n)‖ ≤ J := hJ _ ⟨n, rfl⟩
    have hid : (T + L) (x n) =
        T (x n) + C n (x n) + (L - C n) (x n) := by
      rw [_root_.add_apply, _root_.sub_apply,
        add_assoc, add_sub_cancel]
    have hrow : ‖(T + L) (x n)‖ ≤ J + ‖L - C n‖ * ‖x n‖ := by
      rw [hid]
      exact (norm_add_le _ _).trans
        (add_le_add ht' ((L - C n).le_opNorm (x n)))
    have hhigh := (hD (x n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hrow hi') hd.le)
    have habs := mul_le_mul_of_nonneg_right hn.le (norm_nonneg (x n))
    unfold R
    linarith only [hhigh, habs]
  apply squeeze_zero_norm' (a := fun n => ‖L - C n‖ * R)
  · filter_upwards [hbound] with n hn
    exact ((L - C n).le_opNorm (x n)).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  · simpa only [zero_mul] using herr.mul_const R

end

theorem a_compact_moving_coefficient_recovers_one_high_cauchy_sequence :
    ∀ {E : Type u} {Y : Type v} {F : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace E] [CompleteSpace Y]
      (T : E →L[ℝ] Y) (ι : E →L[ℝ] F),
      Function.Injective ι →
      ∀ A : ℝ, 0 < A →
      (∀ x, ‖x‖ ≤ A * (‖T x‖ + ‖ι x‖)) →
      ∀ C : ℕ → E →L[ℝ] Y,
      (∀ n, IsCompactOperator (C n)) → CauchySeq C →
      ∀ x : ℕ → E,
      CauchySeq (fun n => ι (x n)) →
      CauchySeq (fun n => T (x n) + C n (x n)) →
      CauchySeq x := by
  intro E Y F _ _ _ _ _ _ _ _ T ι hi A _ hA C hk hc x hz ht
  obtain ⟨L, hlim⟩ := cauchySeq_tendsto_of_complete hc
  have hL : IsCompactOperator L :=
    isCompactOperator_of_tendsto hlim (Eventually.of_forall hk)
  obtain ⟨D, hd, hD⟩ := fixed_compact_estimate T ι hi A hA L hL
  have herr := moving_error T ι C L hlim D hd hD x hz ht
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ht
  have hfixed : Tendsto (fun n => (T + L) (x n)) atTop (𝓝 y) := by
    simpa only [_root_.add_apply, _root_.sub_apply,
      add_assoc, add_sub_cancel, add_zero] using hy.add herr
  exact recover_differences (T + L) ι D hD x hfixed.cauchySeq hz

private theorem checkedExpected :
  ∀ {E : Type u} {Y : Type v} {F : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace E] [CompleteSpace Y]
      (T : E →L[ℝ] Y) (ι : E →L[ℝ] F),
      Function.Injective ι →
      ∀ A : ℝ, 0 < A →
      (∀ x, ‖x‖ ≤ A * (‖T x‖ + ‖ι x‖)) →
      ∀ C : ℕ → E →L[ℝ] Y,
      (∀ n, IsCompactOperator (C n)) → CauchySeq C →
      ∀ x : ℕ → E,
      CauchySeq (fun n => ι (x n)) →
      CauchySeq (fun n => T (x n) + C n (x n)) →
      CauchySeq x := a_compact_moving_coefficient_recovers_one_high_cauchy_sequence.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalACompactMovingCoefficientRecoversOneHighCauchySequence
