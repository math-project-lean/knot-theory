import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeParameterChoice

/-! An arbitrary additional real cone-order threshold can be dominated while
preserving the actual rational compatibility and whole-interval angular gap.
No particular analytic threshold is assumed known or proved here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeParameterChoice
open KnotHolonomy KnotHolonomy.Dots.Interface
open KnotHolonomy.Analysis.TwistedCircleGap

/-- Positive integer enlargement of the sealed compatible denominator. -/
def enlargedNu (k : ℕ) (q : ℚ) (N : ℕ) : ℕ := canonicalNu k q * (N + 1)

theorem canonicalNu_le_enlargedNu (k : ℕ) (q : ℚ) (N : ℕ) :
    canonicalNu k q ≤ enlargedNu k q N := by
  unfold enlargedNu
  nlinarith

theorem threshold_lt_enlargedNu (k : ℕ) (q : ℚ) (N : ℕ) : N < enlargedNu k q N := by
  have h := canonicalNu_pos k q
  unfold enlargedNu
  nlinarith

theorem enlargedNu_pos (k : ℕ) (q : ℚ) (N : ℕ) : 0 < enlargedNu k q N :=
  (Nat.zero_le N).trans_lt (threshold_lt_enlargedNu k q N)

theorem denominator_dvd_enlargedNu (k : ℕ) (q : ℚ) (N : ℕ) : q.den ∣ enlargedNu k q N :=
  dvd_mul_of_dvd_left (denominator_dvd_canonicalNu k q) _

theorem enlargedNu_compatible (k : ℕ) (q : ℚ) (N : ℕ) :
    ∃ n : ℤ, (enlargedNu k q N : ℝ) * (q : ℝ) = (n : ℝ) := by
  obtain ⟨n, hn⟩ := canonicalNu_compatible k q
  refine ⟨n * ((N : ℤ) + 1), ?_⟩
  simp only [enlargedNu, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
  nlinarith

theorem enlargedNu_chamber_bound (m k N : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (q : ℚ) (hq : (q : ℝ) = (x : ℝ)) :
    (k : ℝ) + 2 < (enlargedNu k q N : ℝ) * chamberGap m :=
  (canonicalNu_chamber_bound m k hm x q hq).trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast canonicalNu_le_enlargedNu k q N)
      (chamber_gap_pos m hm).le)

theorem enlargedNu_all_frequencies (m k N : ℕ) (hm : 2 ≤ m) (x y : ParameterInterval m)
    (q : ℚ) (hq : (q : ℝ) = (x : ℝ)) (n : ℤ) :
    (k : ℝ) + 2 < (enlargedNu k q N : ℝ) * ‖twistedSymbol (-2 * (y : ℝ)) n‖ :=
  (enlargedNu_chamber_bound m k N hm x q hq).trans_le
    (mul_le_mul_of_nonneg_left (chamber_gap_le_frequency m hm y n) (Nat.cast_nonneg _))

/-- An independently supplied analytic threshold is dominated; it is never inferred
from the angular bound itself. The actual spectral carrier remains unchanged. -/
theorem exists_compatible_cone_above (m k : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) (threshold : ℝ) :
    ∃ nu : ℕ, 0 < nu ∧ threshold < (nu : ℝ) ∧
      (∃ n : ℤ, (nu : ℝ) * (x : ℝ) = (n : ℝ)) ∧
      ((k : ℝ) + 2) / nu < chamberGap m ∧
      ∀ (y : ParameterInterval m) (n : ℤ), (k : ℝ) + 2 < (nu : ℝ) * ‖twistedSymbol (-2 * (y : ℝ)) n‖ := by
  obtain ⟨q, hq⟩ := hx.2.2
  obtain ⟨N, hN⟩ := exists_nat_gt threshold
  refine ⟨enlargedNu k q N, enlargedNu_pos k q N, ?_, ?_, ?_,
    fun y n => enlargedNu_all_frequencies m k N hm x y q hq n⟩
  · exact hN.trans (by exact_mod_cast threshold_lt_enlargedNu k q N)
  · simpa only [hq] using enlargedNu_compatible k q N
  · apply (div_lt_iff₀ (show (0 : ℝ) < enlargedNu k q N by
      exact_mod_cast enlargedNu_pos k q N)).mpr
    simpa only [mul_comm] using enlargedNu_chamber_bound m k N hm x q hq

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeParameterChoice
