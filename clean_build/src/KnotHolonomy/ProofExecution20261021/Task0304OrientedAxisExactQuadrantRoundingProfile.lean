import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304OrientedAxisExactQuadrantRoundingProfile

private theorem glue_hasDerivAt (s : ℝ) :
    HasDerivAt expNegInvGlue ((s⁻¹)^2 * expNegInvGlue s) s := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) s

private theorem glue_lt_one (s : ℝ) : expNegInvGlue s < 1 := by
  by_cases hs : s ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hs]
    norm_num
  · have hs' : 0 < s := lt_of_not_ge hs
    rw [expNegInvGlue, ite_eq_right hs]
    apply Real.exp_lt_one_iff.mpr
    have hi : 0 < s⁻¹ := inv_pos.mpr hs'
    linarith

private theorem glue_eq_of_pos {s t : ℝ} (hs : 0 < s)
    (h : expNegInvGlue s = expNegInvGlue t) : s = t := by
  have ht : 0 < t := by
    by_contra ht
    have hz := expNegInvGlue.zero_of_nonpos (le_of_not_gt ht)
    have hp := expNegInvGlue.pos_of_pos hs
    rw [h, hz] at hp
    linarith
  have he : Real.exp (-s⁻¹) = Real.exp (-t⁻¹) := by
    simpa [expNegInvGlue, not_le.mpr hs, not_le.mpr ht] using h
  have hi : s⁻¹ = t⁻¹ := by
    have he' := Real.exp_injective he
    linarith
  have hi' := congrArg (fun u : ℝ => u⁻¹) hi
  simpa only [inv_inv] using hi'

private theorem glue_derivative_pos {s : ℝ} (hs : 0 < s) :
    0 < (s⁻¹)^2 * expNegInvGlue s := by
  have hi : 0 < s⁻¹ := inv_pos.mpr hs
  have hg := expNegInvGlue.pos_of_pos hs
  positivity

private theorem profile_hasDerivAt (δ r : ℝ) :
    HasDerivAt
      (fun s : ℝ => (δ * expNegInvGlue (s + 1), δ * expNegInvGlue (1 - s)))
      (δ * ((r + 1)⁻¹)^2 * expNegInvGlue (r + 1),
        -(δ * ((1 - r)⁻¹)^2 * expNegInvGlue (1 - r))) r := by
  have hplus : HasDerivAt (fun s : ℝ => s + 1) 1 r :=
    (hasDerivAt_id r).add_const 1
  have hminus : HasDerivAt (fun s : ℝ => 1 - s) (-1) r :=
    (hasDerivAt_id r).const_sub 1
  simpa [Function.comp_def, mul_assoc] using
    ((((glue_hasDerivAt (r + 1)).scomp r hplus).const_mul δ).prodMk
      (((glue_hasDerivAt (1 - r)).scomp r hminus).const_mul δ))

theorem exists_small_oriented_axis_exact_smooth_quadrant_rounding_profile
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ → ℝ × ℝ,
      ContDiff ℝ ∞ c ∧
      Function.Injective c ∧
      (∀ r : ℝ, 0 ≤ (c r).1 ∧ (c r).1 < δ ∧
        0 ≤ (c r).2 ∧ (c r).2 < δ) ∧
      (∀ r : ℝ, 0 < (c r).1 + (c r).2) ∧
      (∀ r : ℝ, r ≤ -1 → (c r).1 = 0) ∧
      (∀ r : ℝ, 1 ≤ r → (c r).2 = 0) ∧
      (∀ r : ℝ, deriv c r ≠ 0) ∧
      (∀ r : ℝ, (c r).1 = 0 ↔ r ≤ -1) ∧
      (∀ r : ℝ, (c r).2 = 0 ↔ 1 ≤ r) ∧
      (∀ r : ℝ, -1 < r → 0 < deriv (fun s : ℝ => (c s).1) r) ∧
      (∀ r : ℝ, r < 1 → deriv (fun s : ℝ => (c s).2) r < 0) := by
  let c : ℝ → ℝ × ℝ := fun r =>
    (δ * expNegInvGlue (r + 1), δ * expNegInvGlue (1 - r))
  have hleft : ContDiff ℝ ∞ (fun r : ℝ => δ * expNegInvGlue (r + 1)) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => δ)).smul
      (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const))
  have hright : ContDiff ℝ ∞ (fun r : ℝ => δ * expNegInvGlue (1 - r)) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => δ)).smul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have hsmooth : ContDiff ℝ ∞ c := by
    have h1 : ContDiff ℝ ∞ (fun r : ℝ =>
        (δ * expNegInvGlue (r + 1)) • ((1, 0) : ℝ × ℝ)) :=
      hleft.smul contDiff_const
    have h2 : ContDiff ℝ ∞ (fun r : ℝ =>
        (δ * expNegInvGlue (1 - r)) • ((0, 1) : ℝ × ℝ)) :=
      hright.smul contDiff_const
    have he : (fun r : ℝ =>
        (δ * expNegInvGlue (r + 1)) • ((1, 0) : ℝ × ℝ) +
          (δ * expNegInvGlue (1 - r)) • ((0, 1) : ℝ × ℝ)) = c := by
      funext r
      apply Prod.ext <;> simp [c]
    rw [← he]
    exact h1.add h2
  have hinjective : Function.Injective c := by
    intro x y hxy
    have hfirst : expNegInvGlue (x + 1) = expNegInvGlue (y + 1) := by
      have hf : δ * expNegInvGlue (x + 1) = δ * expNegInvGlue (y + 1) :=
        congrArg Prod.fst hxy
      exact mul_left_cancel₀ hδ.ne' hf
    have hsecond : expNegInvGlue (1 - x) = expNegInvGlue (1 - y) := by
      have hf : δ * expNegInvGlue (1 - x) = δ * expNegInvGlue (1 - y) :=
        congrArg Prod.snd hxy
      exact mul_left_cancel₀ hδ.ne' hf
    by_cases hx : 0 < x + 1
    · have he := glue_eq_of_pos hx hfirst
      linarith
    · have hx' : 0 < 1 - x := by linarith
      have he := glue_eq_of_pos hx' hsecond
      linarith
  have hbounds (r : ℝ) : 0 ≤ (c r).1 ∧ (c r).1 < δ ∧
      0 ≤ (c r).2 ∧ (c r).2 < δ := by
    change 0 ≤ δ * expNegInvGlue (r + 1) ∧ δ * expNegInvGlue (r + 1) < δ ∧
      0 ≤ δ * expNegInvGlue (1 - r) ∧ δ * expNegInvGlue (1 - r) < δ
    refine ⟨mul_nonneg hδ.le (expNegInvGlue.nonneg _), ?_,
      mul_nonneg hδ.le (expNegInvGlue.nonneg _), ?_⟩
    · calc
        δ * expNegInvGlue (r + 1) < δ * 1 :=
          mul_lt_mul_of_pos_left (glue_lt_one (r + 1)) hδ
        _ = δ := mul_one δ
    · calc
        δ * expNegInvGlue (1 - r) < δ * 1 :=
          mul_lt_mul_of_pos_left (glue_lt_one (1 - r)) hδ
        _ = δ := mul_one δ
  have haxisF : ∀ r : ℝ, (c r).1 = 0 ↔ r ≤ -1 := by
    intro r
    change δ * expNegInvGlue (r + 1) = 0 ↔ r ≤ -1
    constructor
    · intro hz
      have hg : expNegInvGlue (r + 1) = 0 :=
        mul_left_cancel₀ hδ.ne' (by simpa only [mul_zero] using hz)
      have hh := expNegInvGlue.zero_iff_nonpos.mp hg
      linarith
    · intro hr
      rw [expNegInvGlue.zero_of_nonpos (by linarith : r + 1 ≤ 0), mul_zero]
  have haxisS : ∀ r : ℝ, (c r).2 = 0 ↔ 1 ≤ r := by
    intro r
    change δ * expNegInvGlue (1 - r) = 0 ↔ 1 ≤ r
    constructor
    · intro hz
      have hg : expNegInvGlue (1 - r) = 0 :=
        mul_left_cancel₀ hδ.ne' (by simpa only [mul_zero] using hz)
      have hh := expNegInvGlue.zero_iff_nonpos.mp hg
      linarith
    · intro hr
      rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - r ≤ 0), mul_zero]
  refine ⟨c, hsmooth, hinjective, hbounds, ?_, ?_, ?_, ?_, haxisF, haxisS, ?_, ?_⟩
  · intro r
    change 0 < δ * expNegInvGlue (r + 1) + δ * expNegInvGlue (1 - r)
    by_cases hr : 0 < r + 1
    · exact add_pos_of_pos_of_nonneg
        (mul_pos hδ (expNegInvGlue.pos_of_pos hr))
        (mul_nonneg hδ.le (expNegInvGlue.nonneg _))
    · have hs : 0 < 1 - r := by linarith
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg hδ.le (expNegInvGlue.nonneg _))
        (mul_pos hδ (expNegInvGlue.pos_of_pos hs))
  · intro r hr
    change δ * expNegInvGlue (r + 1) = 0
    rw [expNegInvGlue.zero_of_nonpos (by linarith : r + 1 ≤ 0), mul_zero]
  · intro r hr
    change δ * expNegInvGlue (1 - r) = 0
    rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - r ≤ 0), mul_zero]
  · intro r
    have hd : deriv c r =
        (δ * ((r + 1)⁻¹)^2 * expNegInvGlue (r + 1),
          -(δ * ((1 - r)⁻¹)^2 * expNegInvGlue (1 - r))) :=
      (profile_hasDerivAt δ r).deriv
    rw [hd]
    intro hzero
    by_cases hr : 0 < r + 1
    · have hp : 0 < δ * ((r + 1)⁻¹)^2 * expNegInvGlue (r + 1) := by
        rw [mul_assoc]
        exact mul_pos hδ (glue_derivative_pos hr)
      have hf := congrArg Prod.fst hzero
      change δ * ((r + 1)⁻¹)^2 * expNegInvGlue (r + 1) = 0 at hf
      exact (ne_of_gt hp) hf
    · have hs : 0 < 1 - r := by linarith
      have hp : 0 < δ * ((1 - r)⁻¹)^2 * expNegInvGlue (1 - r) := by
        rw [mul_assoc]
        exact mul_pos hδ (glue_derivative_pos hs)
      have hf := congrArg Prod.snd hzero
      change -(δ * ((1 - r)⁻¹)^2 * expNegInvGlue (1 - r)) = 0 at hf
      linarith
  · intro r hr
    have hplus : HasDerivAt (fun s : ℝ => s + 1) 1 r :=
      (hasDerivAt_id r).add_const 1
    have hd : HasDerivAt (fun s : ℝ => (c s).1)
        (δ * ((r + 1)⁻¹)^2 * expNegInvGlue (r + 1)) r := by
      simpa [Function.comp_def, mul_assoc] using
        (((glue_hasDerivAt (r + 1)).scomp r hplus).const_mul δ)
    rw [hd.deriv, mul_assoc]
    exact mul_pos hδ (glue_derivative_pos (by linarith))
  · intro r hr
    have hminus : HasDerivAt (fun s : ℝ => 1 - s) (-1) r :=
      (hasDerivAt_id r).const_sub 1
    have hd : HasDerivAt (fun s : ℝ => (c s).2)
        (-(δ * ((1 - r)⁻¹)^2 * expNegInvGlue (1 - r))) r := by
      simpa [Function.comp_def, mul_assoc] using
        (((glue_hasDerivAt (1 - r)).scomp r hminus).const_mul δ)
    rw [hd.deriv]
    have hp : 0 < δ * ((1 - r)⁻¹)^2 * expNegInvGlue (1 - r) := by
      rw [mul_assoc]
      exact mul_pos hδ (glue_derivative_pos (by linarith))
    linarith

end KnotHolonomy.ProofExecution20261021.Task0304OrientedAxisExactQuadrantRoundingProfile
