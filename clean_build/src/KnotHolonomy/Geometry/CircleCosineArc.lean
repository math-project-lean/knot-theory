import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Exact cosine classification of an ordered Circle source arc

For two ordered angles strictly inside one turn, the cosine relative to their
midpoint exceeds the endpoint cosine exactly between the angles. The proof
uses the literal difference-to-product identity and sine signs on (-pi,pi).
No additional half-turn width restriction is required.
-/
noncomputable section
open Set
namespace KnotHolonomy.Geometry.CircleCosineArc

/-- The actual cosine difference factors at the two literal boundary angles. -/
theorem cosine_difference (R L θ : ℝ) :
    Real.cos (θ - (R + L) / 2) - Real.cos ((L - R) / 2) =
      -2 * Real.sin ((θ - R) / 2) * Real.sin ((θ - L) / 2) := by
  rw [Real.cos_sub_cos]
  have ha : (θ - (R + L) / 2 + (L - R) / 2) / 2 = (θ - R) / 2 := by ring
  have hb : (θ - (R + L) / 2 - (L - R) / 2) / 2 = (θ - L) / 2 := by ring
  rw [ha, hb]

/-- Both actual half-angle factors lie strictly within the sine sign interval. -/
theorem half_arguments_mem_Ioo (R L θ : ℝ) (hR : 0 < R) (hRL : R < L)
    (hL : L < 2 * Real.pi) (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    (θ - R) / 2 ∈ Ioo (-Real.pi) Real.pi ∧ (θ - L) / 2 ∈ Ioo (-Real.pi) Real.pi := by
  have hR' := hRL.trans hL
  have hL' := hR.trans hRL
  constructor <;> constructor <;> linarith [hθ.1, hθ.2]

/-- Strict upper cosine comparison is exactly the open arc between the boundaries. -/
theorem cos_gt_iff (R L θ : ℝ) (hR : 0 < R) (hRL : R < L)
    (hL : L < 2 * Real.pi) (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    Real.cos ((L - R) / 2) < Real.cos (θ - (R + L) / 2) ↔ R < θ ∧ θ < L := by
  have hb := half_arguments_mem_Ioo R L θ hR hRL hL hθ
  have hd := cosine_difference R L θ
  constructor
  · intro h
    by_contra hn
    simp only [not_and_or, not_lt] at hn
    rcases hn with hn | hn
    · have ha : Real.sin ((θ - R) / 2) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hb.1.1.le
      have ha' : Real.sin ((θ - L) / 2) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hb.2.1.le
      have hp := mul_nonneg_of_nonpos_of_nonpos ha ha'
      nlinarith
    · have ha : 0 ≤ Real.sin ((θ - R) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hb.1.2.le
      have ha' : 0 ≤ Real.sin ((θ - L) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hb.2.2.le
      have hp := mul_nonneg ha ha'
      nlinarith
  · rintro ⟨h₁, h₂⟩
    have ha : 0 < Real.sin ((θ - R) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) hb.1.2
    have ha' : Real.sin ((θ - L) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hb.2.1
    have hp := mul_neg_of_pos_of_neg ha ha'
    nlinarith

/-- Strict lower cosine comparison is exactly the open complementary arc. -/
theorem cos_lt_iff (R L θ : ℝ) (hR : 0 < R) (hRL : R < L)
    (hL : L < 2 * Real.pi) (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    Real.cos (θ - (R + L) / 2) < Real.cos ((L - R) / 2) ↔ θ < R ∨ L < θ := by
  have hb := half_arguments_mem_Ioo R L θ hR hRL hL hθ
  have hd := cosine_difference R L θ
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have ha : 0 ≤ Real.sin ((θ - R) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hn.1]) hb.1.2.le
    have ha' : Real.sin ((θ - L) / 2) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hn.2]) hb.2.1.le
    have hp := mul_nonpos_of_nonneg_of_nonpos ha ha'
    nlinarith
  · rintro (h | h)
    · have ha : Real.sin ((θ - R) / 2) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hb.1.1
      have ha' : Real.sin ((θ - L) / 2) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hb.2.1
      have hp := mul_pos_of_neg_of_neg ha ha'
      nlinarith
    · have ha : 0 < Real.sin ((θ - R) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) hb.1.2
      have ha' : 0 < Real.sin ((θ - L) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) hb.2.2
      have hp := mul_pos ha ha'
      nlinarith

/-- Cosine equality occurs exactly at the actual two boundary angles. -/
theorem cos_eq_iff (R L θ : ℝ) (hR : 0 < R) (hRL : R < L)
    (hL : L < 2 * Real.pi) (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    Real.cos (θ - (R + L) / 2) = Real.cos ((L - R) / 2) ↔ θ = R ∨ θ = L := by
  constructor
  · intro h
    by_cases ho : θ < R ∨ L < θ
    · have hl := (cos_lt_iff R L θ hR hRL hL hθ).mpr ho
      exact False.elim (hl.ne h)
    · push Not at ho
      by_cases heR : θ = R
      · exact Or.inl heR
      · by_cases heL : θ = L
        · exact Or.inr heL
        · have hg := (cos_gt_iff R L θ hR hRL hL hθ).mpr
            ⟨lt_of_le_of_ne ho.1 (Ne.symm heR), lt_of_le_of_ne ho.2 heL⟩
          exact False.elim (hg.ne h.symm)
  · intro h
    rcases h with h | h
    · subst θ
      have he := cosine_difference R L R
      simp only [sub_self, zero_div, Real.sin_zero, mul_zero, zero_mul] at he
      exact sub_eq_zero.mp he
    · subst θ
      have he := cosine_difference R L L
      simp only [sub_self, zero_div, Real.sin_zero, mul_zero] at he
      exact sub_eq_zero.mp he

end KnotHolonomy.Geometry.CircleCosineArc

