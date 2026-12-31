import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# A smooth disk definer supported outside a strict source core

This module uses only Mathlib. The scalar function is identically zero on an
open core and agrees with the standard function "one minus squared norm" near
the unit source boundary. The latter equality determines its entire boundary
first derivative.

Status: source written and reviewed statically; no Lean process was run by its
author. Compilation and downstream integration remain the main session's work.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace Independent0702.SupportedDiskDefiner

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The cutoff is expressed in squared norm, so it is smooth at the origin too. -/
def rho (a b : ℝ) (p : E2) : ℝ :=
  (1 - ‖p‖ ^ 2) *
    Real.smoothTransition ((‖p‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

/-- No parameter inequalities are needed for smoothness of the total formula. -/
theorem rho_contDiff (a b : ℝ) : ContDiff ℝ ∞ (rho a b) := by
  have hs : ContDiff ℝ ∞ (fun p : E2 => ‖p‖ ^ 2) := contDiff_norm_sq ℝ
  exact (contDiff_const.sub hs).mul
    (Real.smoothTransition.contDiff.comp
      ((hs.sub contDiff_const).div_const (b ^ 2 - a ^ 2)))

theorem denominator_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < b ^ 2 - a ^ 2 :=
  sub_pos.mpr ((sq_lt_sq₀ ha.le (ha.trans hab).le).2 hab)

/-- On the closed unit disk the new radial factor will be at most one. -/
theorem rho_nonneg (a b : ℝ) {p : E2} (hp : ‖p‖ ≤ 1) :
    0 ≤ rho a b p := by
  have hs : ‖p‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg p) (by norm_num : (0 : ℝ) ≤ 1)).2 hp
  exact mul_nonneg (by simpa using sub_nonneg.mpr hs)
    (Real.smoothTransition.nonneg _)

/-- The scalar vanishes on the entire closed source core of radius a. -/
theorem rho_eq_zero_of_norm_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {p : E2} (hp : ‖p‖ ≤ a) :
    rho a b p = 0 := by
  have hs : ‖p‖ ^ 2 ≤ a ^ 2 := (sq_le_sq₀ (norm_nonneg p) ha.le).2 hp
  have ht : (‖p‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (denominator_pos ha hab).le
  simp only [rho, Real.smoothTransition.zero_of_nonpos ht, mul_zero]

theorem rho_eq_zero_of_norm_lt {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {p : E2} (hp : ‖p‖ < a) :
    rho a b p = 0 :=
  rho_eq_zero_of_norm_le ha hab hp.le

/-- Each point strictly inside the core has a genuine open zero germ. -/
theorem rho_eventuallyEq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {p : E2} (hp : ‖p‖ < a) :
    rho a b =ᶠ[𝓝 p] (fun _ : E2 => (0 : ℝ)) := by
  have hN : {q : E2 | ‖q‖ < a} ∈ 𝓝 p :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hp
  filter_upwards [hN] with q hq
  exact rho_eq_zero_of_norm_lt ha hab hq

/-- In particular, the entire first jet on the strict core is zero. -/
theorem fderiv_rho_eq_zero_of_norm_lt {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {p : E2} (hp : ‖p‖ < a) :
    fderiv ℝ (rho a b) p = 0 := by
  simpa only [fderiv_const_apply] using (rho_eventuallyEq_zero ha hab hp).fderiv_eq

theorem rho_eq_zero_of_norm_eq_one (a b : ℝ) {p : E2} (hp : ‖p‖ = 1) :
    rho a b p = 0 := by
  simp only [rho, hp, one_pow, sub_self, zero_mul]

/-- Near every unit source point the transition has already reached one. -/
theorem rho_eventuallyEq_one_sub_norm_sq {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {p : E2} (hp : ‖p‖ = 1) :
    rho a b =ᶠ[𝓝 p] (fun q : E2 => 1 - ‖q‖ ^ 2) := by
  have hbp : b < ‖p‖ := by simpa only [hp] using hb
  have hN : {q : E2 | b < ‖q‖} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hbp
  filter_upwards [hN] with q hq
  have hs : b ^ 2 < ‖q‖ ^ 2 :=
    (sq_lt_sq₀ (ha.trans hab).le (norm_nonneg q)).2 hq
  have ht : 1 ≤ (‖q‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) := by
    apply (le_div_iff₀ (denominator_pos ha hab)).2
    nlinarith
  simp only [rho, Real.smoothTransition.one_of_one_le ht, mul_one]

/-- The full boundary derivative has the standard squared-norm formula. -/
theorem fderiv_rho_of_norm_eq_one {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {p : E2} (hp : ‖p‖ = 1) :
    fderiv ℝ (rho a b) p = -(2 • innerSL ℝ p) := by
  rw [(rho_eventuallyEq_one_sub_norm_sq ha hab hb hp).fderiv_eq,
    fderiv_const_sub, fderiv_norm_sq_apply]

/-- The outward radial derivative is -2, including a non-neat original map. -/
theorem fderiv_rho_apply_self_of_norm_eq_one {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {p : E2} (hp : ‖p‖ = 1) :
    fderiv ℝ (rho a b) p p = -2 := by
  rw [fderiv_rho_of_norm_eq_one ha hab hb hp]
  simp [innerSL_apply_apply, real_inner_self_eq_norm_sq, hp]

end Independent0702.SupportedDiskDefiner

