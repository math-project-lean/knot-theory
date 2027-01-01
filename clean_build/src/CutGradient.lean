import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Filter Set
open scoped Topology

namespace Knot036.Excision

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false

private theorem second_deriv_eq_zero_on_open_constant
    (f : ℝ → ℝ) (U : Set ℝ) (c : ℝ) (hU : IsOpen U)
    (hConst : EqOn f (fun _ => c) U) (x : ℝ) (hx : x ∈ U) :
    deriv (deriv f) x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => c) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) (fun _ hy => hConst hy)
  simpa only [deriv_const', deriv_const] using he.deriv.deriv_eq

theorem second_deriv_bounded_of_constant_ends
    (f : ℝ → ℝ) (a b cL cR : ℝ) (hf : ContDiff ℝ 2 f)
    (hL : EqOn f (fun _ => cL) (Iic a)) (hR : EqOn f (fun _ => cR) (Ici b)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, |deriv (deriv f) x| ≤ M := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hc : Continuous (deriv (deriv f)) := hf'.continuous_deriv_one
  have hCompact : IsCompact (Icc a b) := isCompact_Icc
  obtain ⟨D, hD⟩ := hCompact.exists_bound_of_continuousOn hc.continuousOn
  have hM : 0 < max 1 D := zero_lt_one.trans_le (le_max_left 1 D)
  refine ⟨max 1 D, hM, fun x => ?_⟩
  by_cases hl : x < a
  · have hz := second_deriv_eq_zero_on_open_constant f (Iio a) cL isOpen_Iio
      (fun _ ht => hL (mem_Iio.mp ht).le) x hl
    simpa only [hz, abs_zero] using hM.le
  by_cases hr : b < x
  · have hz := second_deriv_eq_zero_on_open_constant f (Ioi b) cR isOpen_Ioi
      (fun _ ht => hR (mem_Ioi.mp ht).le) x hr
    simpa only [hz, abs_zero] using hM.le
  have hx : x ∈ Icc a b := ⟨le_of_not_gt hl, le_of_not_gt hr⟩
  have hxBound := hD x hx
  rw [Real.norm_eq_abs] at hxBound
  exact hxBound.trans (le_max_right 1 D)

private theorem quadratic_taylor_upper
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (M : ℝ)
    (hM : ∀ t, deriv (deriv f) t ≤ M) (x y : ℝ) :
    f y ≤ f x + deriv f x * (y - x) + (M / 2) * (y - x) ^ 2 := by
  let R (t : ℝ) := f x + deriv f x * (t - x) + (M / 2) * (t - x) ^ 2 - f t
  let Q (t : ℝ) := deriv f x + M * (t - x) - deriv f t
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hShift (t : ℝ) : HasDerivAt (fun z : ℝ => z - x) 1 t :=
    (hasDerivAt_id' t).sub_const x
  have hLinear (c t : ℝ) : HasDerivAt (fun z : ℝ => c * (z - x)) c t := by
    simpa only [mul_one] using (hShift t).const_mul c
  have hQuad (t : ℝ) : HasDerivAt (fun z : ℝ => (M / 2) * (z - x) ^ 2) (M * (t - x)) t := by
    convert ((hShift t).fun_pow 2).const_mul (M / 2) using 1 <;> norm_num <;> ring
  have hR (t : ℝ) : HasDerivAt R (Q t) t :=
    (((hLinear (deriv f x) t).const_add (f x)).add (hQuad t)).sub ((hd t).hasDerivAt)
  have hQ (t : ℝ) : HasDerivAt Q (M - deriv (deriv f) t) t :=
    ((hLinear M t).const_add (deriv f x)).sub ((hd' t).hasDerivAt)
  have hQmono : Monotone Q :=
    monotone_of_deriv_nonneg (fun t => (hQ t).differentiableAt) (fun t => by
      rw [(hQ t).deriv]
      exact sub_nonneg.mpr (hM t))
  have hQx : Q x = 0 := by simp [Q]
  have hRd : Differentiable ℝ R := fun t => (hR t).differentiableAt
  have hRright : MonotoneOn R (Ici x) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x) hRd.continuous.continuousOn
      hRd.differentiableOn (fun t ht => by
        rw [(hR t).deriv, ← hQx]
        exact hQmono (mem_Ici.mp (interior_subset ht)))
  have hRleft : AntitoneOn R (Iic x) :=
    antitoneOn_of_deriv_nonpos (convex_Iic x) hRd.continuous.continuousOn
      hRd.differentiableOn (fun t ht => by
        rw [(hR t).deriv, ← hQx]
        exact hQmono (mem_Iic.mp (interior_subset ht)))
  have hRx : R x = 0 := by simp [R]
  have hRy : R x ≤ R y := by
    rcases le_total x y with hxy | hyx
    · exact hRright (mem_Ici.mpr le_rfl) hxy hxy
    · exact hRleft hyx (mem_Iic.mpr le_rfl) hyx
  rw [hRx] at hRy
  exact sub_nonneg.mp hRy

theorem deriv_sq_le_of_nonneg
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hf0 : ∀ x, 0 ≤ f x)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x, |deriv (deriv f) x| ≤ M) (x : ℝ) :
    (deriv f x) ^ 2 ≤ 2 * M * f x := by
  have hUpper : ∀ t, deriv (deriv f) t ≤ M :=
    fun t => (le_abs_self _).trans (hBound t)
  rcases eq_or_lt_of_le hM with hZero | hPos
  · subst M
    by_cases hz : deriv f x = 0
    · simp [hz]
    let y := x - (f x + 1) / deriv f x
    have hTaylor := quadratic_taylor_upper f hf 0 hUpper x y
    have hValue : f x + deriv f x * (y - x) + (0 / 2 : ℝ) * (y - x) ^ 2 = -1 := by
      dsimp only [y]
      field_simp [hz] <;> ring
    rw [hValue] at hTaylor
    linarith only [hTaylor, hf0 y]
  · let y := x - deriv f x / M
    have hTaylor := quadratic_taylor_upper f hf M hUpper x y
    have hValue : f x + deriv f x * (y - x) + (M / 2) * (y - x) ^ 2 =
        f x - (deriv f x) ^ 2 / (2 * M) := by
      dsimp only [y]
      field_simp [hPos.ne'] <;> ring
    rw [hValue] at hTaylor
    have hDiv : (deriv f x) ^ 2 / (2 * M) ≤ f x := by
      linarith only [hTaylor, hf0 y]
    have hProd := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hPos)).mp hDiv
    simpa only [mul_comm] using hProd

private theorem tangent_sq (u v r s : ℝ) (hUnit : u ^ 2 + v ^ 2 = 1)
    (hTan : u * r + v * s = 0) :
    v ^ 2 * (r ^ 2 + s ^ 2) = r ^ 2 ∧ u ^ 2 * (r ^ 2 + s ^ 2) = s ^ 2 := by
  have hCross : (u * r) ^ 2 = (v * s) ^ 2 := by
    have hNeg : u * r = -(v * s) := by linarith only [hTan]
    rw [hNeg, neg_sq]
  constructor
  · calc
      v ^ 2 * (r ^ 2 + s ^ 2) = v ^ 2 * r ^ 2 + (v * s) ^ 2 := by ring
      _ = v ^ 2 * r ^ 2 + (u * r) ^ 2 := by rw [hCross]
      _ = (u ^ 2 + v ^ 2) * r ^ 2 := by ring
      _ = r ^ 2 := by rw [hUnit, one_mul]
  · calc
      u ^ 2 * (r ^ 2 + s ^ 2) = (u * r) ^ 2 + u ^ 2 * s ^ 2 := by ring
      _ = (v * s) ^ 2 + u ^ 2 * s ^ 2 := by rw [hCross]
      _ = (u ^ 2 + v ^ 2) * s ^ 2 := by ring
      _ = s ^ 2 := by rw [hUnit, one_mul]

private theorem gradient_le_of_large
    (a b S M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hS : 0 ≤ S) (hM : 0 ≤ M) (hLarge : 1 / 2 ≤ b ^ 2)
    (hBound : b ^ 2 * S ≤ 2 * M * a) : S ≤ 8 * M * a * b := by
  have hbSq : b ^ 2 ≤ b := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hb1 hb
  have hHalf := hLarge.trans hbSq
  have hHalfS := (mul_le_mul_of_nonneg_right hLarge hS).trans hBound
  have hFactor : 0 ≤ 8 * M * a := mul_nonneg (mul_nonneg (by norm_num) hM) ha
  calc
    S = 2 * ((1 / 2) * S) := by ring
    _ ≤ 2 * (2 * M * a) := mul_le_mul_of_nonneg_left hHalfS (by norm_num)
    _ = (8 * M * a) * (1 / 2) := by ring
    _ ≤ 8 * M * a * b := mul_le_mul_of_nonneg_left hHalf hFactor

theorem cutoff_gradient_bound
    (f g : ℝ → ℝ) (a b fL gL fR gR : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hUnit : ∀ x, f x ^ 2 + g x ^ 2 = 1)
    (hfL : EqOn f (fun _ => fL) (Iic a)) (hgL : EqOn g (fun _ => gL) (Iic a))
    (hfR : EqOn f (fun _ => fR) (Ici b)) (hgR : EqOn g (fun _ => gR) (Ici b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (deriv f x) ^ 2 + (deriv g x) ^ 2 ≤ C * f x * g x := by
  obtain ⟨F, hF, hF2⟩ := second_deriv_bounded_of_constant_ends f a b fL fR hf hfL hfR
  obtain ⟨G, hG, hG2⟩ := second_deriv_bounded_of_constant_ends g a b gL gR hg hgL hgR
  let M := max F G
  have hM : 0 ≤ M := hF.le.trans (le_max_left F G)
  refine ⟨8 * M, mul_nonneg (by norm_num) hM, fun x => ?_⟩
  have hfB := deriv_sq_le_of_nonneg f hf hf0 M hM (fun t => (hF2 t).trans (le_max_left F G)) x
  have hgB := deriv_sq_le_of_nonneg g hg hg0 M hM (fun t => (hG2 t).trans (le_max_right F G)) x
  have hdF : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdG : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hD : HasDerivAt (fun t => f t ^ 2 + g t ^ 2)
      (2 * f x * deriv f x + 2 * g x * deriv g x) x := by
    simpa using (((hdF x).hasDerivAt.fun_pow 2).fun_add ((hdG x).hasDerivAt.fun_pow 2))
  rw [show (fun t => f t ^ 2 + g t ^ 2) = (fun _ : ℝ => 1) from funext hUnit] at hD
  have hTan : f x * deriv f x + g x * deriv g x = 0 := by
    have he := hD.deriv
    rw [deriv_const] at he
    linarith only [he]
  let S := (deriv f x) ^ 2 + (deriv g x) ^ 2
  have hS : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf1 : f x ≤ 1 := le_of_sq_le_sq (by
    rw [one_pow]
    linarith only [hUnit x, sq_nonneg (g x)]) zero_le_one
  have hg1 : g x ≤ 1 := le_of_sq_le_sq (by
    rw [one_pow]
    linarith only [hUnit x, sq_nonneg (f x)]) zero_le_one
  obtain ⟨hgS, hfS⟩ := tangent_sq (f x) (g x) (deriv f x) (deriv g x) (hUnit x) hTan
  by_cases hLarge : (1 / 2 : ℝ) ≤ g x ^ 2
  · exact gradient_le_of_large (f x) (g x) S M (hf0 x) (hg0 x) hg1 hS hM hLarge
      (hgS.trans_le hfB)
  · have hOther : (1 / 2 : ℝ) ≤ f x ^ 2 := by
      linarith only [hUnit x, lt_of_not_ge hLarge]
    calc
      S ≤ 8 * M * g x * f x := gradient_le_of_large (g x) (f x) S M
        (hg0 x) (hf0 x) hf1 hS hM hOther (hfS.trans_le hgB)
      _ = 8 * M * f x * g x := by ring

#print axioms second_deriv_bounded_of_constant_ends
#print axioms deriv_sq_le_of_nonneg
#print axioms cutoff_gradient_bound

end Knot036.Excision
end
