import KnotHolonomy.ProofExecution20261113.OriginalTwoAdmissibleOrdersSeparateAllNonzeroCoverPeriods

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open KnotHolonomy.ProofExecution20261113.OriginalTwoAdmissibleOrdersSeparateAllNonzeroCoverPeriods

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedBoundedChargesAvoidEveryPeriodOnOneTrueCover

private theorem remaining_gap (c f x J : ℝ) (hc : 0 < c) (hf : 0 < f)
    (hx : f / 50 ≤ |x|) (hJ : |J| < c * (f / 64) + c * f / 512) :
    c * f / 512 ≤ |J - c * x| := by
  have ht : c * |x| ≤ |J| + |J - c * x| := calc
    c * |x| = |c * x| := by rw [abs_mul, abs_of_pos hc]
    _ = |J + -(J - c * x)| := by rw [show J + -(J - c * x) = c * x by ring]
    _ ≤ |J| + |-(J - c * x)| := abs_add_le _ _
    _ = _ := by rw [abs_neg]
  linarith only [ht, hJ, mul_le_mul_of_nonneg_left hx hc.le, mul_pos hc hf]

theorem the_same_order_before_all_errors_keeps_a_uniform_gap_even_from_every_cover_integer :
  ∀ (m : ℕ) (_hm : 2 ≤ m) (freq e : ℝ),
    freq = 2 / (21 * (m : ℝ)) → 0 < freq → 0 < e → e < 3 * freq / 4 →
    ∃ d : ℕ, (d = 4 ∨ d = 5) ∧
      let ν := 21 * m * d
      (0 < (ν : ℝ) ∧ (ν : ℝ) * freq = ((2 * d : ℕ) : ℝ)) ∧
      ∀ (δ : ℝ), 0 < δ → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (C : Bool → ℝ), (∀ e, 0 ≤ C e) →
      ∃ ζ₀ : ℝ, 0 < ζ₀ ∧
      ∀ (P : ℕ) (γ b Y : ℝ), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ 1 / 8 →
        (ν : ℝ) * b^2 ≤ 1 →
        (1 - γ^2) * Y ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * freq^2) + 2 * (1/2 : ℝ)^2 * b^2 →
        ∀ (ζ J : ℝ), 0 < ζ → ζ ≤ ζ₀ →
          |J| < Y + ((1 : ℝ) + (8/3 : ℝ) * (C true + C false)) * ζ →
          (∀ σ k l : ℤ, |σ| ≤ 1 →
            δ ≤ |J - 2 * Real.pi^2 * ((σ : ℝ) * e + 2 * (k : ℝ) + 4 * freq * (l : ℝ))|) →
          ∀ σ z : ℤ, |σ| ≤ 1 →
            δ₀ ≤ |J - 2 * Real.pi^2 * ((σ : ℝ) * e + 2 * (z : ℝ) / (ν : ℝ))| := by
  intro m hm freq e hfreq hf he hu
  obtain ⟨d, hd, hν, hsep, henergy⟩ :=
    one_of_the_two_true_orders_separates_every_nonzero_integral_cover_shift_before_the_geometry
      m hm freq e hfreq hf he hu
  refine ⟨d, hd, ?_⟩
  intro ν
  refine ⟨hν, ?_⟩
  intro δ hδ
  let c := 2 * Real.pi ^ 2
  have hc : 0 < c := by unfold c; positivity
  let M := c * freq / 512
  have hM : 0 < M := by unfold M; positivity
  refine ⟨min δ M, lt_min hδ hM, ?_⟩
  intro C hC
  let R := (1 : ℝ) + (8/3 : ℝ) * (C true + C false)
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) (add_nonneg (hC true) (hC false)))
  refine ⟨M / R, div_pos hM hR, ?_⟩
  intro P γ b Y hP hγ hb hY ζ J _ hζ hJ hgap σ z hσ
  by_cases hz : z = 0
  · subst z
    exact (min_le_left δ M).trans (by simpa using hgap σ 0 0 hσ)
  · have hbound : Y ≤ c * (freq / 64) := henergy P γ b Y hP hγ hb hY
    have herr : R * ζ ≤ M := by
      rw [mul_comm]
      exact (le_div_iff₀ hR).mp hζ
    have hsmall : |J| < c * (freq / 64) + M :=
      hJ.trans_le (add_le_add hbound herr)
    exact (min_le_right δ M).trans
      (remaining_gap c freq _ J hc hf (hsep σ z hσ hz) hsmall)

end KnotHolonomy.ProofExecution20261113.OriginalSeparatedBoundedChargesAvoidEveryPeriodOnOneTrueCover
