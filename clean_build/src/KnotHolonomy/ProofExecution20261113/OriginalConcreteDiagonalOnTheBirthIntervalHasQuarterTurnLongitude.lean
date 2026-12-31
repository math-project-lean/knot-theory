import KnotHolonomy.ConcretePhase
import KnotHolonomy.DiagonalRiley
import KnotHolonomy.DiagonalInverse
import KnotHolonomy.BirthBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
open Set

namespace KnotHolonomy.ProofExecution20261113.OriginalConcreteDiagonalOnTheBirthIntervalHasQuarterTurnLongitude

/- The two sines in the Riley identity have different scales. Keep the
   argument of the sine in [0,1/2] until after applying the cubic estimate. -/
private theorem sine_on_half_interval {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (1 / 2)) :
    23 / 24 * v ≤ Real.sin v := by
  have hv2 : v ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hv.1 hv.2 2
  have hv3 := mul_le_mul_of_nonneg_right hv2 hv.1
  calc
    23 / 24 * v ≤ v - v ^ 3 / 6 := by nlinarith only [hv3]
    _ ≤ Real.sin v := Real.sin_ge_sub_cube hv.1

private theorem diagonal_small_angles {m u : ℝ} (hm : 2 ≤ m)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    u / m ∈ Icc (0 : ℝ) (1 / 2) ∧
    u / (2 * m) ∈ Icc (0 : ℝ) (1 / 4) := by
  have hm0 : 0 < m := by linarith
  constructor
  · refine ⟨div_nonneg hu.1 hm0.le, ?_⟩
    apply (div_le_iff₀ hm0).mpr
    linarith [hu.2]
  · refine ⟨div_nonneg hu.1 (by positivity), ?_⟩
    apply (div_le_iff₀ (show 0 < 2 * m by positivity)).mpr
    linarith [hu.2]

private theorem first_diagonal_term {m u : ℝ} (hm : 2 ≤ m)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (23 / 24) ^ 2 * u ^ 2 / 4 ≤
      m ^ 2 * Real.sin (u / (2 * m)) ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hv := (diagonal_small_angles hm hu).2
  have hs : 23 / 24 * (u / (2 * m)) ≤ Real.sin (u / (2 * m)) :=
    sine_on_half_interval ⟨hv.1, hv.2.trans (by norm_num)⟩
  have hscaled : 23 / 24 * u / 2 ≤ m * Real.sin (u / (2 * m)) := by
    calc
      23 / 24 * u / 2 = m * (23 / 24 * (u / (2 * m))) := by
        field_simp
      _ ≤ m * Real.sin (u / (2 * m)) :=
        mul_le_mul_of_nonneg_left hs hm0.le
  have hu0 := hu.1
  calc
    (23 / 24) ^ 2 * u ^ 2 / 4 = (23 / 24 * u / 2) ^ 2 := by ring
    _ ≤ (m * Real.sin (u / (2 * m))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hscaled 2
    _ = m ^ 2 * Real.sin (u / (2 * m)) ^ 2 := mul_pow _ _ _

/- Only the second term requires strict positivity of u. Compare the
   scaled numerator directly to sin u before squaring, so the denominator
   that cancels is the actual denominator of the diagonal identity. -/
private theorem second_diagonal_term {m u : ℝ} (hm : 2 ≤ m)
    (hu : u ∈ Icc (0 : ℝ) 1) (hu0 : 0 < u) :
    (23 / 24 : ℝ) ^ 2 / 4 ≤
      m ^ 2 * (Real.sin (u / m) ^ 2 / (4 * Real.sin u ^ 2)) := by
  have hm0 : 0 < m := by linarith
  have hsu : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [hu.2, Real.pi_gt_three])
  have hsmall := sine_on_half_interval (diagonal_small_angles hm hu).1
  have hscaled : 23 / 24 * Real.sin u ≤ m * Real.sin (u / m) := by
    calc
      23 / 24 * Real.sin u ≤ 23 / 24 * u :=
        mul_le_mul_of_nonneg_left (Real.sin_le hu.1) (by norm_num)
      _ = m * (23 / 24 * (u / m)) := by
        field_simp
      _ ≤ m * Real.sin (u / m) := mul_le_mul_of_nonneg_left hsmall hm0.le
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 23 / 24 * Real.sin u) hscaled 2
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (show 0 < 4 * Real.sin u ^ 2 by positivity)).mpr
  calc
    (23 / 24 : ℝ) ^ 2 / 4 * (4 * Real.sin u ^ 2) =
        (23 / 24 * Real.sin u) ^ 2 := by ring
    _ ≤ (m * Real.sin (u / m)) ^ 2 := hsq
    _ = m ^ 2 * Real.sin (u / m) ^ 2 := mul_pow _ _ _

private theorem scaled_sine_upper {m t : ℝ} (hm : 2 ≤ m)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m))) :
    m ^ 2 * Real.sin t ^ 2 ≤ 9 / 25 := by
  have hm0 : 0 < m := by linarith
  have ht0 := (smallPhase_angle_bounds hm ht).1
  have hsq := pow_le_pow_left₀ ht0.le ht.2 2
  calc
    m ^ 2 * Real.sin t ^ 2 ≤ m ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (sq_nonneg m)
    _ ≤ m ^ 2 * (3 / (5 * m)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg m)
    _ = 9 / 25 := by
      field_simp
      ring

private theorem positive_diagonal_square {m u t : ℝ} (hm : 2 ≤ m)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m)))
    (hu : u ∈ Icc (0 : ℝ) 1) (hu0 : 0 < u)
    (hdiag : Real.sin t ^ 2 = Real.sin (u / (2 * m)) ^ 2 +
      Real.sin (u / m) ^ 2 / (4 * Real.sin u ^ 2)) :
    u ^ 2 ≤ 3 / 5 := by
  have hsum : (23 / 24) ^ 2 * u ^ 2 / 4 + (23 / 24) ^ 2 / 4 ≤ 9 / 25 := by
    calc
      _ ≤ m ^ 2 * Real.sin (u / (2 * m)) ^ 2 +
          m ^ 2 * (Real.sin (u / m) ^ 2 / (4 * Real.sin u ^ 2)) :=
        add_le_add (first_diagonal_term hm hu) (second_diagonal_term hm hu hu0)
      _ = m ^ 2 * Real.sin t ^ 2 := by rw [hdiag, mul_add]
      _ ≤ 9 / 25 := scaled_sine_upper hm ht
  linarith only [hsum]

/- Inverting Q on the entire birth interval avoids extending the
   terminal-interval relation carried by PhaseModel. -/
private theorem actual_diagonal_square (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    diagonalParameter m hm t ^ 2 ≤ 3 / 5 := by
  have hu := diagonalParameter_mem m hm t
  rcases eq_or_lt_of_le hu.1 with hz | hp
  · rw [← hz]
    norm_num
  · have hq := diagonalQ_diagonalParameter m hm t ht
    have htrig := diagonal_trig_of_q m hm (diagonalParameter m hm t) t hu hp hq
    exact positive_diagonal_square (m := (m : ℝ)) (by exact_mod_cast hm) ht hu hp htrig

private theorem sine_from_birth {m t : ℝ} (hm : 2 ≤ m)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m))) :
    1 / (2 * m) ≤ Real.sin t := by
  have hm0 : 0 < m := by linarith
  have hpos : 0 < 1 / (2 * m) := by positivity
  have hunit : 1 / (2 * m) ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 2 * m by positivity)).mpr
    linarith
  have hb := (birthFrequency_bounds hm).1
  have ha : 0 < 2 * Real.pi * birthFrequency m := by positivity
  have hhalf := (smallPhase_angle_bounds hm ht).2
  have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ 2 * Real.pi * birthFrequency m by
      linarith [Real.pi_pos]) hhalf.le ht.1
  rwa [phase_birth_angle, Real.sin_arcsin (by linarith) hunit] at hmono

private theorem diagonal_cosines {m u : ℝ} (hm : 2 ≤ m)
    (hu : u ∈ Icc (0 : ℝ) 1) (hsq : u ^ 2 ≤ 3 / 5) :
    31 / 32 ≤ Real.cos (u / (2 * m)) ∧ 7 / 10 ≤ Real.cos u := by
  have hv := (diagonal_small_angles hm hu).2
  have hv2 := pow_le_pow_left₀ hv.1 hv.2 2
  constructor
  · calc
      31 / 32 ≤ 1 - (u / (2 * m)) ^ 2 / 2 := by linarith only [hv2]
      _ ≤ Real.cos (u / (2 * m)) := Real.one_sub_sq_div_two_le_cos
  · calc
      7 / 10 ≤ 1 - u ^ 2 / 2 := by linarith only [hsq]
      _ ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos

private theorem tangent_linear_bound {v c : ℝ} (hv : 0 ≤ v)
    (hc : 0 < c) (hcos : c ≤ Real.cos v) :
    Real.tan v ≤ v / c := by
  have hpos := hc.trans_le hcos
  rw [Real.tan_eq_sin_div_cos]
  apply (div_le_div_iff₀ hpos hc).mpr
  calc
    Real.sin v * c ≤ v * c := mul_le_mul_of_nonneg_right (Real.sin_le hv) hc.le
    _ ≤ v * Real.cos v := mul_le_mul_of_nonneg_left hcos hv

private theorem tangent_product_comparison {m u : ℝ} (hm : 2 ≤ m)
    (hu : u ∈ Icc (0 : ℝ) 1) (hsq : u ^ 2 ≤ 3 / 5) :
    0 ≤ Real.tan (u / (2 * m)) * Real.tan u ∧
    Real.tan (u / (2 * m)) * Real.tan u ≤
      (u / (2 * m) / (31 / 32)) * (u / (7 / 10)) := by
  obtain ⟨hcosSmall, hcosLarge⟩ := diagonal_cosines hm hu hsq
  obtain ⟨huπ, hv0, hvπ⟩ := smallPhase_parameter_bounds hm hu
  have htu := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hu.1 huπ.le
  have htv := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hv0 hvπ.le
  have hsmall := tangent_linear_bound hv0 (by norm_num) hcosSmall
  have hlarge := tangent_linear_bound hu.1 (by norm_num) hcosLarge
  exact ⟨mul_nonneg htv htu, mul_le_mul hsmall hlarge htu (htv.trans hsmall)⟩

private theorem tangent_product_below_birth {m u : ℝ} (hm : 2 ≤ m)
    (hsq : u ^ 2 ≤ 3 / 5) :
    (u / (2 * m) / (31 / 32)) * (u / (7 / 10)) < 1 / (2 * m) := by
  have hm0 : 0 < m := by linarith
  have hc : u ^ 2 < (31 / 32) * (7 / 10) := by linarith only [hsq]
  have hratio : u ^ 2 / ((31 / 32) * (7 / 10)) < 1 :=
    (div_lt_one (by norm_num : (0 : ℝ) < (31 / 32) * (7 / 10))).mpr hc
  calc
    _ = (u ^ 2 / ((31 / 32) * (7 / 10))) * (1 / (2 * m)) := by ring
    _ < 1 * (1 / (2 * m)) := mul_lt_mul_of_pos_right hratio (by positivity)
    _ = 1 / (2 * m) := one_mul _

private theorem longitude_ratio_lt_one {m u t : ℝ} (hm : 2 ≤ m)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m)))
    (hu : u ∈ Icc (0 : ℝ) 1) (hsq : u ^ 2 ≤ 3 / 5) :
    Real.tan (u / (2 * m)) * Real.tan u * Real.cos t / Real.sin t < 1 := by
  have hm0 : 0 < m := by linarith
  have hb := sine_from_birth hm ht
  have hs : 0 < Real.sin t := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hnonneg, hproduct⟩ := tangent_product_comparison hm hu hsq
  apply (div_lt_one hs).mpr
  calc
    _ ≤ Real.tan (u / (2 * m)) * Real.tan u * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one t) hnonneg
    _ = Real.tan (u / (2 * m)) * Real.tan u := mul_one _
    _ ≤ (u / (2 * m) / (31 / 32)) * (u / (7 / 10)) := hproduct
    _ < 1 / (2 * m) := tangent_product_below_birth hm hsq
    _ ≤ Real.sin t := hb

private theorem negative_double_arctan {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    -(Real.pi / 2) ≤ -2 * Real.arctan r ∧ -2 * Real.arctan r ≤ 0 := by
  have hpos := Real.arctan_nonneg.mpr hr
  have hquarter : Real.arctan r ≤ Real.pi / 4 := by
    calc
      Real.arctan r ≤ Real.arctan 1 := Real.arctan_le_arctan_iff.mpr hr1.le
      _ = Real.pi / 4 := Real.arctan_one
  constructor
  · linarith only [hquarter]
  · linarith only [hpos]

theorem one_concrete_diagonal_on_the_birth_interval_has_quarter_turn_longitude :
    ∀ (m : ℕ) (hm : 2 ≤ m) (t : ℝ),
      t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ))) →
      -(Real.pi / 2) ≤ (concretePhaseModel m hm).beta t ∧
      (concretePhaseModel m hm).beta t ≤ 0 := by
  intro m hm t ht
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hu := diagonalParameter_mem m hm t
  have hsq := actual_diagonal_square m hm t ht
  have hnonneg := smallLongitudeArgument_nonneg (u := diagonalParameter m hm) hm' ht hu
  have hlt := longitude_ratio_lt_one hm' ht hu hsq
  rw [concretePhaseModel_beta m hm]
  unfold smallLongitudePhase
  exact negative_double_arctan hnonneg hlt

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (t : ℝ),
      t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ))) →
      -(Real.pi / 2) ≤ (concretePhaseModel m hm).beta t ∧
      (concretePhaseModel m hm).beta t ≤ 0 := one_concrete_diagonal_on_the_birth_interval_has_quarter_turn_longitude

end KnotHolonomy.ProofExecution20261113.OriginalConcreteDiagonalOnTheBirthIntervalHasQuarterTurnLongitude
