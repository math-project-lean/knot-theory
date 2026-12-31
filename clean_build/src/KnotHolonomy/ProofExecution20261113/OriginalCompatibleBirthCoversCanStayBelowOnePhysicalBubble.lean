import KnotHolonomy.Handoff20261011.BirthTargetParameterInterval
import KnotHolonomy.Dots.Development.SingularAnalysis.BoundaryAngular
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
open KnotHolonomy KnotHolonomy.Handoff20261011 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Analysis.TwistedCircleGap

namespace KnotHolonomy.ProofExecution20261113.OriginalCompatibleBirthCoversCanStayBelowOnePhysicalBubble

private theorem inside {m : ℝ} (hm : 2 ≤ m) :
    birthFrequency m < 2 / (21 * m) ∧ 2 / (21 * m) < 3 / (10 * Real.pi * m) := by
  have hp : 0 < m := by linarith
  constructor
  · apply (mul_lt_mul_iff_right₀ hp).mp
    rw [show m * (2 / (21 * m)) = 2 / 21 by field_simp]
    refine lt_of_le_of_lt (birthFrequency_bounds hm).2.2 ?_
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [Real.pi_gt_d4]
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hp, mul_lt_mul_of_pos_right Real.pi_lt_d4 hp]

private theorem large_degree {m ν a b : ℝ} (hν : 84 * m ≤ ν)
    (ha : 0 < a) (hab : a < b) (hb : b < 1 / 4)
    (hlo : 1 / (4 * Real.pi) ≤ m * a) (hhi : m * a ≤ 91 / (360 * Real.pi))
    (hend : m * b = 3 / (10 * Real.pi)) :
    max (1 / (b - a)) (1 / boundaryGap a b) < ν ∧ 1 < ν * boundaryGap a b := by
  have hw : 1 / 84 < m * (b - a) := by
    have h : (1 : ℝ) / 84 < 17 / (360 * Real.pi) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith only [Real.pi_lt_d4]
    have he : (17 : ℝ) / (360 * Real.pi) =
        3 / (10 * Real.pi) - 91 / (360 * Real.pi) := by field_simp; ring
    linarith only [h, he, hhi, hend]
  have hw' : 1 < ν * (b - a) := by
    linarith only [hw, mul_le_mul_of_nonneg_right hν (sub_nonneg.mpr hab.le)]
  have hg : boundaryGap a b = 2 * a := by
    unfold boundaryGap intervalGap
    exact min_eq_left (by linarith only [hab, hb])
  have hg' : 1 < ν * boundaryGap a b := by
    rw [hg]
    have h : (1 : ℝ) / 84 < 1 / (4 * Real.pi) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith only [Real.pi_lt_d4]
    linarith only [h, hlo, mul_le_mul_of_nonneg_right hν ha.le]
  exact ⟨max_lt ((div_lt_iff₀ (sub_pos.mpr hab)).mpr hw')
    ((div_lt_iff₀ (boundaryGap_pos ha (by linarith only [hb]))).mpr hg'), hg'⟩

private theorem lifted_cost {m d P : ℝ} (hm : 0 < m) (hd : d ≤ 100)
    (hp : 0 ≤ P) (hc : P ≤ m / 87) :
    21 * m * d * (4 * P * (2 / (21 * m))^2) ≤ 1600 / 1827 := by
  calc
    _ = 16 * d * P / (21 * m) := by field_simp; ring
    _ ≤ 1600 / 1827 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_right hd hp, hc]

private theorem lifted_energy {ν C γ h Y : ℝ} (hν : 0 < ν)
    (hc : ν * C ≤ 1600 / 1827) (hg : |γ| ≤ 1 / 8) (hh : ν * h^2 ≤ 1)
    (hy : (1 - γ^2) * Y ≤ 4 * Real.pi^2 * C + 2 * (1/2 : ℝ)^2 * h^2) :
    ν * Y ≤ (15 / 16 : ℝ) * (4 * Real.pi^2) := by
  rcases le_total Y 0 with hn | hn
  · exact (mul_nonpos_of_nonneg_of_nonpos hν.le hn).trans (by positivity)
  have hs : γ^2 ≤ 1 / 64 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hg
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have hπ : 9 < Real.pi^2 := by
    linarith only [mul_pos (sub_pos.mpr Real.pi_gt_three)
      (show 0 < Real.pi + 3 by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hs (mul_nonneg hν.le hn)
  have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg Real.pi)
  have h3 := mul_le_mul_of_nonneg_left hy hν.le
  linarith only [h1, h2, h3, hh, hπ]

theorem a_range_of_actual_compatible_birth_covers_stays_below_one_physical_bubble :
  ∀ (m : ℕ) (ω : ℝ), 2 ≤ m → ω = 2 / (21 * (m : ℝ)) →
    ∀ d : ℕ, 4 ≤ d → d ≤ 100 →
    let ν := 21 * m * d
    let a := birthTargetLowerResidue m
    let b := birthTargetUpperResidue m
    0 < (ν : ℝ) ∧ (ν : ℝ) * ω = ((2 * d : ℕ) : ℝ) ∧
    0 < a ∧ a < ω ∧ ω < b ∧ b < 1 / 4 ∧
    max (1 / (b - a)) (1 / boundaryGap a b) < (ν : ℝ) ∧
    1 < (ν : ℝ) * boundaryGap a b ∧
    ∀ (P : ℕ) (γ h Y : ℝ), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ 1/8 → (ν : ℝ) * h^2 ≤ 1 →
      (1 - γ^2) * Y ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * ω^2) + 2 * (1/2 : ℝ)^2 * h^2 →
      (ν : ℝ) * (4 * (P : ℝ) * ω^2) ≤ 1600 / 1827 ∧
      (ν : ℝ) * Y ≤ (15 / 16 : ℝ) * (4 * Real.pi^2) ∧
      (15 / 16 : ℝ) * (4 * Real.pi^2) < 4 * Real.pi^2 := by
  intro m ω hm hω d hd hd'
  dsimp only
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdR' : (d : ℝ) ≤ 100 := by exact_mod_cast hd'
  have hν : ((21 * m * d : ℕ) : ℝ) = 21 * (m : ℝ) * (d : ℝ) := by push_cast; rfl
  have hlarge : 84 * (m : ℝ) ≤ ((21 * m * d : ℕ) : ℝ) := by
    rw [hν]
    linarith only [mul_le_mul_of_nonneg_left hdR hp.le]
  have hpos : 0 < ((21 * m * d : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hlarge
  obtain ⟨ha, hab, hb⟩ := birthTargetResidue_bounds m hm
  obtain ⟨_, hlo, hhi⟩ := birthFrequency_bounds hmR
  have hend : (m : ℝ) * birthTargetUpperResidue m = 3 / (10 * Real.pi) := by
    unfold birthTargetUpperResidue
    field_simp
  obtain ⟨hmax, hgap⟩ := large_degree hlarge ha hab hb hlo hhi hend
  subst ω
  refine ⟨hpos, ?_, ha, (inside hmR).1, (inside hmR).2, hb, hmax, hgap, ?_⟩
  · rw [hν]
    push_cast
    field_simp
  · intro P γ h Y hP hg hh hy
    have hc : ((21 * m * d : ℕ) : ℝ) * (4 * (P : ℝ) * (2 / (21 * (m : ℝ)))^2) ≤
        1600 / 1827 := by
      rw [hν]
      exact lifted_cost hp hdR' (by positivity) hP
    refine ⟨hc, lifted_energy hpos hc hg hh hy, ?_⟩
    linarith only [sq_pos_of_pos Real.pi_pos]

end KnotHolonomy.ProofExecution20261113.OriginalCompatibleBirthCoversCanStayBelowOnePhysicalBubble
