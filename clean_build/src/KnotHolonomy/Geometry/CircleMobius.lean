import TauCeti.KnotTheory.SmoothCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic

/-!
# An explicit rational diffeomorphism of the unit circle

The two real coordinates are `(re-c)/(1-c*re)` and `s*im/(1-c*re)`.
For `s>0` and `c²+s²=1`, the inverse replaces `c` with `-c`.
-/

noncomputable section
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.CircleMobius

attribute [local instance] finrank_real_complex_fact'

variable (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)

def denominator (z : Circle) : ℝ := 1 - c * (z : ℂ).re

def vector (z : Circle) : ℂ :=
  ⟨((z : ℂ).re - c) / denominator c z, s * (z : ℂ).im / denominator c z⟩

include hcs hs in
theorem parameter_abs_lt : |c| < 1 := by
  rw [abs_lt]
  have hp := sq_pos_of_pos hs
  constructor <;> nlinarith [sq_nonneg (c - 1), sq_nonneg (c + 1)]

include hcs hs in
theorem denominator_pos (z : Circle) : 0 < denominator c z := by
  have hr : |(z : ℂ).re| ≤ 1 := by
    simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
  have hm : |c * (z : ℂ).re| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg c) hr)
      (parameter_abs_lt c s hcs hs)
  dsimp [denominator]
  linarith [le_abs_self (c * (z : ℂ).re)]

theorem coordinates_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have hn := congrArg (fun r : ℝ => r ^ 2) (Circle.norm_coe z)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hn
  simpa only [one_pow, pow_two, one_mul] using hn

include hcs hs in
theorem vector_mem_sphere (z : Circle) : vector c s z ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (((z : ℂ).re - c) / denominator c z) * (((z : ℂ).re - c) / denominator c z) +
    (s * (z : ℂ).im / denominator c z) * (s * (z : ℂ).im / denominator c z) = 1 ^ 2
  rw [← pow_two, ← pow_two]
  have hd := (denominator_pos c s hcs hs z).ne'
  have hz := coordinates_sq z
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hd)]
  dsimp [denominator]
  linear_combination (1 - c ^ 2) * hz + (z : ℂ).im ^ 2 * hcs

def map (z : Circle) : Circle := ⟨vector c s z, vector_mem_sphere c s hcs hs z⟩

@[simp] theorem map_re (z : Circle) : (map c s hcs hs z : ℂ).re =
    ((z : ℂ).re - c) / denominator c z := rfl

@[simp] theorem map_im (z : Circle) : (map c s hcs hs z : ℂ).im =
    s * (z : ℂ).im / denominator c z := rfl

theorem denominator_inverse (z : Circle) :
    denominator (-c) (map c s hcs hs z) = s ^ 2 / denominator c z := by
  have hd := (denominator_pos c s hcs hs z).ne'
  simp only [denominator, map_re]
  dsimp [denominator] at hd
  field_simp [hd]
  nlinarith [hcs]

theorem map_inverse (z : Circle) :
    map (-c) s (by simpa using hcs) hs (map c s hcs hs z) = z := by
  have hd := (denominator_pos c s hcs hs z).ne'
  have hsn := hs.ne'
  apply Subtype.ext
  apply Complex.ext
  · simp only [map_re, denominator_inverse c s hcs hs]
    rw [sub_neg_eq_add]
    change (((z : ℂ).re - c) / denominator c z + c) /
      (s ^ 2 / denominator c z) = (z : ℂ).re
    rw [div_div_eq_mul_div]
    apply (div_eq_iff (pow_ne_zero 2 hsn)).mpr
    rw [add_mul, div_mul_cancel₀ _ hd]
    dsimp [denominator]
    linear_combination -(z : ℂ).re * hcs
  · simp only [map_im, denominator_inverse c s hcs hs]
    field_simp [hd, hsn]

theorem contMDiff_map : ContMDiff (𝓡 1) (𝓡 1) ∞ (map c s hcs hs) := by
  have hz : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  have hr := Complex.reCLM.contMDiff.comp hz
  have hi := Complex.imCLM.contMDiff.comp hz
  have hd : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (denominator c) :=
    contMDiff_const.sub (contMDiff_const.mul hr)
  have hre : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle => ((z : ℂ).re - c) / denominator c z) := (hr.sub contMDiff_const).div₀ hd
    (fun z => (denominator_pos c s hcs hs z).ne')
  have him : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle => s * (z : ℂ).im / denominator c z) := (contMDiff_const.mul hi).div₀ hd
    (fun z => (denominator_pos c s hcs hs z).ne')
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (vector c s) := by
    have heq : vector c s = (fun z : Circle =>
        ((((z : ℂ).re - c) / denominator c z : ℝ) : ℂ) +
        (s * (z : ℂ).im / denominator c z : ℝ) • Complex.I) := by
      funext z
      apply Complex.ext <;> simp [vector]
    rw [heq]
    have hof : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun r : ℝ => (r : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff
    exact (hof.comp hre).add (him.smul contMDiff_const)
  exact hv.codRestrict_sphere (vector_mem_sphere c s hcs hs)

def diffeomorph : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv :=
    { toFun := map c s hcs hs
      invFun := map (-c) s (by simpa using hcs) hs
      left_inv := map_inverse c s hcs hs
      right_inv := by
        intro z
        simpa only [neg_neg] using map_inverse (-c) s (by simpa using hcs) hs z }
  contMDiff_toFun := contMDiff_map c s hcs hs
  contMDiff_invFun := contMDiff_map (-c) s (by simpa using hcs) hs

@[simp] theorem diffeomorph_apply (z : Circle) :
    diffeomorph c s hcs hs z = map c s hcs hs z := rfl

theorem map_re_pos_iff (z : Circle) :
    0 < (map c s hcs hs z : ℂ).re ↔ c < (z : ℂ).re := by
  rw [map_re, div_pos_iff_of_pos_right (denominator_pos c s hcs hs z), sub_pos]

theorem map_re_neg_iff (z : Circle) :
    (map c s hcs hs z : ℂ).re < 0 ↔ (z : ℂ).re < c := by
  rw [map_re, div_lt_iff₀ (denominator_pos c s hcs hs z)]
  simp only [zero_mul, sub_neg]

theorem map_re_zero_iff (z : Circle) :
    (map c s hcs hs z : ℂ).re = 0 ↔ (z : ℂ).re = c := by
  rw [map_re, div_eq_zero_iff]
  simp [(denominator_pos c s hcs hs z).ne', sub_eq_zero]

theorem same_im_same_re_or_neg (z w : Circle) (h : (z : ℂ).im = (w : ℂ).im) :
    (z : ℂ).re = (w : ℂ).re ∨ (z : ℂ).re = -(w : ℂ).re := by
  have hz := coordinates_sq z
  have hw := coordinates_sq w
  rw [h] at hz
  have he : (z : ℂ).re ^ 2 = (w : ℂ).re ^ 2 := by linarith
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

theorem exp_re (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem exp_im (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
  simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem hasDerivAt_map_exp_re (θ : ℝ) :
    HasDerivAt (fun t => (map c s hcs hs (Circle.exp t) : ℂ).re)
      (-s ^ 2 * Real.sin θ / (1 - c * Real.cos θ) ^ 2) θ := by
  have hd : 1 - c * Real.cos θ ≠ 0 := by
    simpa only [denominator, exp_re] using (denominator_pos c s hcs hs (Circle.exp θ)).ne'
  have he : HasDerivAt (fun t : ℝ => (Real.cos t - c) / (1 - c * Real.cos t))
      ((-Real.sin θ * (1 - c * Real.cos θ) -
        (Real.cos θ - c) * (0 - c * -Real.sin θ)) / (1 - c * Real.cos θ) ^ 2) θ :=
    ((Real.hasDerivAt_cos θ).sub_const c).div
    ((hasDerivAt_const θ 1).sub ((Real.hasDerivAt_cos θ).const_mul c)) hd
  have hv : ((-Real.sin θ) * (1 - c * Real.cos θ) -
      (Real.cos θ - c) * (c * Real.sin θ)) / (1 - c * Real.cos θ) ^ 2 =
      -s ^ 2 * Real.sin θ / (1 - c * Real.cos θ) ^ 2 := by
    congr 1
    linear_combination Real.sin θ * hcs
  simp only [zero_sub, mul_neg, neg_neg] at he
  rw [hv] at he
  simpa only [map_re, denominator, exp_re, Pi.div_apply, Pi.sub_apply] using he

theorem hasDerivAt_map_exp_im (θ : ℝ) :
    HasDerivAt (fun t => (map c s hcs hs (Circle.exp t) : ℂ).im)
      (s * (Real.cos θ - c) / (1 - c * Real.cos θ) ^ 2) θ := by
  have hd : 1 - c * Real.cos θ ≠ 0 := by
    simpa only [denominator, exp_re] using (denominator_pos c s hcs hs (Circle.exp θ)).ne'
  have he : HasDerivAt (fun t : ℝ => s * Real.sin t / (1 - c * Real.cos t))
      ((s * Real.cos θ * (1 - c * Real.cos θ) -
        s * Real.sin θ * (0 - c * -Real.sin θ)) / (1 - c * Real.cos θ) ^ 2) θ :=
    ((Real.hasDerivAt_sin θ).const_mul s).div
    ((hasDerivAt_const θ 1).sub ((Real.hasDerivAt_cos θ).const_mul c)) hd
  have hv : (s * Real.cos θ * (1 - c * Real.cos θ) -
      s * Real.sin θ * (c * Real.sin θ)) / (1 - c * Real.cos θ) ^ 2 =
      s * (Real.cos θ - c) / (1 - c * Real.cos θ) ^ 2 := by
    congr 1
    linear_combination -(s * c) * (Real.sin_sq_add_cos_sq θ)
  simp only [zero_sub, mul_neg, neg_neg] at he
  rw [hv] at he
  simpa only [map_im, denominator, exp_im, exp_re, Pi.div_apply, Pi.sub_apply] using he

end KnotHolonomy.Geometry.CircleMobius








