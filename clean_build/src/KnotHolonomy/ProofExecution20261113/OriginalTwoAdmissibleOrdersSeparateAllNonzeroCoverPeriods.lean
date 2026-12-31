import Mathlib.Analysis.Real.Pi.Bounds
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
open Set
set_option maxHeartbeats 5200000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoAdmissibleOrdersSeparateAllNonzeroCoverPeriods

private def Separated (d f e : ℝ) : Prop :=
  ∀ z : ℤ, z ≠ 0 → d * f / 50 ≤ |d * e + (z : ℝ) * f|

private theorem choose_order (f e : ℝ) (hf : 0 < f) (he : 0 < e) (hu : e < 3 * f / 4) :
    ∃ d : ℕ, (d = 4 ∨ d = 5) ∧ Separated d f e := by
  by_cases h4 : Separated 4 f e
  · exact ⟨4, Or.inl rfl, by simpa using h4⟩
  refine ⟨5, Or.inr rfl, ?_⟩
  have h5 : Separated 5 f e := by
    intro w _hw
    by_contra hw'
    obtain ⟨z,hz⟩ := not_forall.mp (show ¬ ∀ z : ℤ, z ≠ 0 →
      4 * f / 50 ≤ |4 * e + (z : ℝ) * f| from h4)
    obtain ⟨hne,hz'⟩ := not_imp.mp hz
    obtain ⟨hzl,hzr⟩ := abs_lt.mp (lt_of_not_ge hz')
    obtain ⟨hwl,hwr⟩ := abs_lt.mp (lt_of_not_ge hw')
    have h1 : -1 < 5 * (z : ℝ) - 4 * (w : ℝ) := by
      apply (mul_lt_mul_iff_left₀ hf).mp
      linarith only [hf, hzl, hwr]
    have h2 : 5 * (z : ℝ) - 4 * (w : ℝ) < 1 := by
      apply (mul_lt_mul_iff_left₀ hf).mp
      linarith only [hf, hzr, hwl]
    have h3 : -4 < (z : ℝ) := by
      apply (mul_lt_mul_iff_left₀ hf).mp
      linarith only [hf, hu, hzl]
    have h4' : (z : ℝ) < 1 := by
      apply (mul_lt_mul_iff_left₀ hf).mp
      linarith only [hf, he, hzr]
    have h1i : -1 < 5 * z - 4 * w := by exact_mod_cast h1
    have h2i : 5 * z - 4 * w < 1 := by exact_mod_cast h2
    have h3i : -4 < z := by exact_mod_cast h3
    have h4i : z < 1 := by exact_mod_cast h4'
    omega
  simpa using h5

private theorem signed_bound (d f e N : ℝ) (hd : 0 < d) (hd' : d ≤ 5)
    (hf : 0 < f) (hn : 0 < N) (hN : N * f = 2 * d) (hs : Separated d f e)
    (σ z : ℤ) (hσ : |σ| ≤ 1) (hz : z ≠ 0) :
    f / 50 ≤ |(σ : ℝ) * e + 2 * (z : ℝ) / N| := by
  have hscale : d * (2 * (z : ℝ) / N) = (z : ℝ) * f := by
    rw [← mul_div_assoc, div_eq_iff hn.ne']
    calc
      _ = (z : ℝ) * (2 * d) := by ring
      _ = _ := by rw [← hN]; ring
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, mul_add, hscale, ← mul_div_assoc]
  obtain ⟨hlo,hhi⟩ := abs_le.mp hσ
  have hc : σ = -1 ∨ σ = 0 ∨ σ = 1 := by omega
  rcases hc with rfl | rfl | rfl
  · have h := hs (-z) (neg_ne_zero.mpr hz)
    rw [Int.cast_neg] at h
    rw [Int.cast_neg, Int.cast_one, ← abs_neg (d * (-1 * e) + (z : ℝ) * f)]
    rw [show -(d * (-1 * e) + (z : ℝ) * f) = d * e + -(z : ℝ) * f by ring]
    exact h
  · rw [Int.cast_zero, zero_mul, mul_zero, zero_add, abs_mul, abs_of_pos hf]
    have hz1 : (1 : ℤ) ≤ |z| := by
      have hza := le_abs_self z
      have hzb := neg_le_abs z
      omega
    have hzR : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hz1
    linarith only [hf, mul_le_mul_of_nonneg_right hzR hf.le,
      mul_le_mul_of_nonneg_right hd' hf.le]
  · rw [Int.cast_one, one_mul]
    exact hs z hz

private theorem bound_energy (N m f P γ b Y : ℝ) (hf : 0 < f)
    (hmf : 21 * m * f = 2) (hN : 8 ≤ N * f)
    (hP : P ≤ m / 87) (hγ : |γ| ≤ 1 / 8) (hb : N * b^2 ≤ 1)
    (hY : (1 - γ^2) * Y ≤ 4 * Real.pi^2 * (4 * P * f^2) + 2 * (1/2 : ℝ)^2 * b^2) :
    Y ≤ 2 * Real.pi^2 * (f / 64) := by
  have hγ2 : γ^2 ≤ 1 / 64 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hγ
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  have hb2 : 8 * b^2 ≤ f := by
    linarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg b),
      mul_le_mul_of_nonneg_right hb hf.le]
  have hp : 1827 * P * f^2 ≤ 2 * f := by
    linarith only [mul_le_mul_of_nonneg_right hP (sq_nonneg f),
      congrArg (fun x : ℝ => x * f) hmf]
  have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hscale : 0 < 1 - γ^2 := by linarith only [hγ2]
  apply (mul_le_mul_iff_right₀ hscale).mp
  linarith only [hY, hb2, mul_le_mul_of_nonneg_right hp (sq_nonneg Real.pi),
    mul_le_mul_of_nonneg_right hpi hf.le,
    mul_le_mul_of_nonneg_right hγ2 (mul_nonneg (sq_nonneg Real.pi) hf.le),
    hf]

theorem one_of_the_two_true_orders_separates_every_nonzero_integral_cover_shift_before_the_geometry :
  ∀ (m : ℕ) (_hm : 2 ≤ m) (freq e : ℝ),
    freq = 2 / (21 * (m : ℝ)) → 0 < freq → 0 < e → e < 3 * freq / 4 →
    ∃ d : ℕ, (d = 4 ∨ d = 5) ∧
      let ν := 21 * m * d
      (0 < (ν : ℝ) ∧ (ν : ℝ) * freq = ((2 * d : ℕ) : ℝ)) ∧
      (∀ σ z : ℤ, |σ| ≤ 1 → z ≠ 0 →
        freq / 50 ≤ |(σ : ℝ) * e + 2 * (z : ℝ) / (ν : ℝ)|) ∧
      ∀ (P : ℕ) (γ b Y : ℝ), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ 1 / 8 →
        (ν : ℝ) * b^2 ≤ 1 →
        (1 - γ^2) * Y ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * freq^2) + 2 * (1/2 : ℝ)^2 * b^2 →
        Y ≤ 2 * Real.pi^2 * (freq / 64) := by
  intro m hm freq e hfreq hf he hu
  obtain ⟨d, hd, hs⟩ := choose_order freq e hf he hu
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by rcases hd with rfl | rfl <;> norm_num
  have hd5 : (d : ℝ) ≤ 5 := by rcases hd with rfl | rfl <;> norm_num
  have hd0 : (0 : ℝ) < d := by linarith only [hd4]
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmf : 21 * (m : ℝ) * freq = 2 := by
    rw [mul_comm]
    exact (eq_div_iff (by positivity : 21 * (m : ℝ) ≠ 0)).mp hfreq
  refine ⟨d, hd, ?_⟩
  intro ν
  have hcast : (ν : ℝ) = 21 * (m : ℝ) * d := by simp [ν]
  have hn : 0 < (ν : ℝ) := by rw [hcast]; positivity
  have hN : (ν : ℝ) * freq = 2 * (d : ℝ) := by
    rw [hcast, mul_right_comm, hmf]
  refine ⟨⟨hn, by simpa using hN⟩, signed_bound d freq e ν hd0 hd5 hf hn hN hs, ?_⟩
  intro P γ b Y hP hγ hb hY
  exact bound_energy ν m freq P γ b Y hf hmf (by linarith only [hN, hd4]) hP hγ hb hY

end KnotHolonomy.ProofExecution20261113.OriginalTwoAdmissibleOrdersSeparateAllNonzeroCoverPeriods
