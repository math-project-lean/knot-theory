import KnotHolonomy.Dots.ParameterDomain
import KnotHolonomy.Dots.Development.SingularAnalysis.BoundaryAngular

/-!
# A canonical compatible angular-cone denominator from the frozen family parameters

The actual birth/upper endpoint formulas imply a uniform five-sixths comparison
between the whole-interval angular gap and any target-point gap. An explicit
multiple of a rational parameter's denominator therefore oversizes the required
angular bound throughout that interval. This is arithmetic and actual scalar
frequency control only: no cone-domain/Fredholm/invariant choice independence is
assumed or obtained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set

namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeParameterChoice
open KnotHolonomy KnotHolonomy.Dots.Interface
open KnotHolonomy.Analysis.TwistedCircleGap

/-- The literal upper endpoint of the frozen ParameterInterval. -/
def upper (m : ℕ) : ℝ := 3 / (10 * Real.pi * (m : ℝ))

/-- The existing scalar root gap over the full frozen closed interval. -/
def chamberGap (m : ℕ) : ℝ := boundaryGap (birthFrequency (m : ℝ)) (upper m)

theorem upper_lt_quarter (m : ℕ) (hm : 2 ≤ m) : upper m < 1 / 4 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hpi := Real.pi_gt_three
  unfold upper
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ (m : ℝ) - 2 by linarith)]

theorem parameter_lt_quarter (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) : (x : ℝ) < 1 / 4 :=
  x.property.2.trans_lt (upper_lt_quarter m hm)

theorem birth_lower (m : ℕ) (hm : 2 ≤ m) : 1 / (4 * Real.pi * (m : ℝ)) ≤ birthFrequency (m : ℝ) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hb := (birthFrequency_bounds hmR).2.1
  have he : 1 / (4 * Real.pi * (m : ℝ)) = (1 / (4 * Real.pi)) / m := by ring
  rw [he]
  exact (div_le_iff₀ hm0).mpr (by simpa only [mul_comm] using hb)

/-- The proposed exact ratio is a theorem of the frozen birth and upper endpoint. -/
theorem birth_ge_five_sixths_upper (m : ℕ) (hm : 2 ≤ m) : (5 / 6 : ℝ) * upper m ≤ birthFrequency (m : ℝ) := by
  have he : (5 / 6 : ℝ) * upper m = 1 / (4 * Real.pi * (m : ℝ)) := by
    unfold upper
    ring
  rw [he]
  exact birth_lower m hm

theorem birth_ge_five_sixths_parameter (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    (5 / 6 : ℝ) * (x : ℝ) ≤ birthFrequency (m : ℝ) :=
  (mul_le_mul_of_nonneg_left x.property.2 (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans
    (birth_ge_five_sixths_upper m hm)

/-- Since the actual whole interval lies below 1/4, its pointwise root gap is exactly 2omega. -/
theorem point_gap_eq (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    boundaryGap (x : ℝ) (x : ℝ) = 2 * (x : ℝ) := by
  unfold boundaryGap intervalGap
  rw [min_eq_left (by linarith [parameter_lt_quarter m hm x])]

theorem chamber_gap_eq (m : ℕ) (hm : 2 ≤ m) : chamberGap m = 2 * birthFrequency (m : ℝ) := by
  have hb := birthFrequency_lt_endpoint (m := (m : ℝ)) (by exact_mod_cast hm)
  have hu := upper_lt_quarter m hm
  unfold chamberGap boundaryGap intervalGap
  rw [min_eq_left (by change birthFrequency (m : ℝ) < upper m at hb; linarith)]

theorem chamber_gap_pos (m : ℕ) (hm : 2 ≤ m) : 0 < chamberGap m := by
  rw [chamber_gap_eq m hm]
  exact mul_pos (by norm_num) (birthFrequency_bounds (m := (m : ℝ)) (by exact_mod_cast hm)).1

/-- The whole-interval gap is at least five sixths of every target-point gap. -/
theorem chamber_gap_ge_five_sixths_point (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    (5 / 6 : ℝ) * boundaryGap (x : ℝ) (x : ℝ) ≤ chamberGap m := by
  rw [chamber_gap_eq m hm, point_gap_eq m hm x]
  nlinarith [birth_ge_five_sixths_parameter m hm x]

theorem chamber_gap_le_frequency (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (n : ℤ) :
    chamberGap m ≤ ‖twistedSymbol (-2 * (x : ℝ)) n‖ := by
  apply boundaryGap_le_frequency (birthFrequency_bounds (m := (m : ℝ)) (by exact_mod_cast hm)).1
    (lt_trans (upper_lt_quarter m hm) (by norm_num : (1 / 4 : ℝ) < 1 / 2)) x.property

/-- The gap bound is attained at zero integer frequency at the actual birth endpoint. -/
theorem chamber_gap_attained_at_birth (m : ℕ) (hm : 2 ≤ m) :
    chamberGap m = ‖twistedSymbol (-2 * birthFrequency (m : ℝ)) 0‖ := by
  rw [chamber_gap_eq m hm, norm_twistedSymbol]
  simp only [Int.cast_zero, zero_add, neg_mul, abs_neg]
  rw [abs_of_pos (mul_pos (by norm_num) (birthFrequency_bounds (m := (m : ℝ)) (by exact_mod_cast hm)).1)]

/-- Explicit denominator depending only on the rational point and fixed Sobolev order. -/
def canonicalNu (k : ℕ) (q : ℚ) : ℕ := q.den * (k + 3)

theorem canonicalNu_pos (k : ℕ) (q : ℚ) : 0 < canonicalNu k q :=
  Nat.mul_pos q.den_pos (by omega)

theorem denominator_dvd_canonicalNu (k : ℕ) (q : ℚ) : q.den ∣ canonicalNu k q :=
  ⟨k + 3, rfl⟩

theorem denominator_mul_cast (q : ℚ) : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
  rw [Rat.cast_def]
  field_simp

theorem canonicalNu_compatible (k : ℕ) (q : ℚ) :
    ∃ n : ℤ, (canonicalNu k q : ℝ) * (q : ℝ) = (n : ℝ) := by
  refine ⟨((k : ℤ) + 3) * q.num, ?_⟩
  have h := denominator_mul_cast q
  simp only [canonicalNu, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
  nlinarith

/-- At any rational target in the frozen family chamber the explicit denominator gives
strictly more than twice the order-k angular threshold. -/
theorem canonicalNu_point_oversized (m k : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (q : ℚ) (hq : (q : ℝ) = (x : ℝ)) :
    2 * ((k : ℝ) + 2) < (canonicalNu k q : ℝ) * boundaryGap (x : ℝ) (x : ℝ) := by
  have hx0 : (0 : ℝ) < x := (parameterHolonomy m hm x).property.1
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (hq.symm ▸ hx0)
  have hn0 : 0 < q.num := Rat.num_pos.mpr hq0
  have hn : (1 : ℝ) ≤ q.num := by exact_mod_cast (show (1 : ℤ) ≤ q.num by omega)
  have hnum := denominator_mul_cast q
  rw [hq] at hnum
  rw [point_gap_eq m hm x]
  simp only [canonicalNu, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have hm := mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 3 by positivity) (sub_nonneg.mpr hn)
  nlinarith

/-- The SAME denominator exceeds the required threshold on the whole closed interval. -/
theorem canonicalNu_chamber_bound (m k : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (q : ℚ) (hq : (q : ℝ) = (x : ℝ)) :
    (k : ℝ) + 2 < (canonicalNu k q : ℝ) * chamberGap m := by
  have hpoint := canonicalNu_point_oversized m k hm x q hq
  have hgap := mul_le_mul_of_nonneg_left (chamber_gap_ge_five_sixths_point m hm x)
    (Nat.cast_nonneg (canonicalNu k q) : (0 : ℝ) ≤ _)
  nlinarith [show (0 : ℝ) ≤ k by positivity]

/-- Literal uniform angular-frequency lower bound for all points of the frozen interval. -/
theorem canonicalNu_all_frequencies (m k : ℕ) (hm : 2 ≤ m) (x y : ParameterInterval m)
    (q : ℚ) (hq : (q : ℝ) = (x : ℝ)) (n : ℤ) :
    (k : ℝ) + 2 < (canonicalNu k q : ℝ) * ‖twistedSymbol (-2 * (y : ℝ)) n‖ :=
  (canonicalNu_chamber_bound m k hm x q hq).trans_le
    (mul_le_mul_of_nonneg_left (chamber_gap_le_frequency m hm y n) (Nat.cast_nonneg _))

/-- The exact quotient form displayed in the revised manuscript. -/
theorem canonicalNu_chamber_quotient (m k : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (q : ℚ) (hq : (q : ℝ) = (x : ℝ)) :
    ((k : ℝ) + 2) / (canonicalNu k q : ℝ) < chamberGap m := by
  apply (div_lt_iff₀ (show (0 : ℝ) < canonicalNu k q by exact_mod_cast canonicalNu_pos k q)).mpr
  simpa only [mul_comm] using canonicalNu_chamber_bound m k hm x q hq

/-- Direct application to the actual frozen rational spectral inputs.
This returns a compatible angular bound, not a cone metric or analytic domain. -/
theorem exists_compatible_angular_cone (m k : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) :
    ∃ nu : ℕ, 0 < nu ∧ (∃ n : ℤ, (nu : ℝ) * (x : ℝ) = (n : ℝ)) ∧
      ((k : ℝ) + 2) / nu < chamberGap m ∧
      ∀ (y : ParameterInterval m) (n : ℤ), (k : ℝ) + 2 < (nu : ℝ) * ‖twistedSymbol (-2 * (y : ℝ)) n‖ := by
  rcases hx.2.2 with ⟨q, hq⟩
  refine ⟨canonicalNu k q, canonicalNu_pos k q, ?_, canonicalNu_chamber_quotient m k hm x q hq,
    fun y n => canonicalNu_all_frequencies m k hm x y q hq n⟩
  simpa only [hq] using canonicalNu_compatible k q

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeParameterChoice
