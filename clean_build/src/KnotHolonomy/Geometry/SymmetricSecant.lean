import TauCeti.Analysis.Calculus.Hadamard

/-! Smooth divided differences at reflected source parameters, built from the
existing Hadamard factor. No injectivity or nonvanishing is hidden in a definition. -/

noncomputable section
open Set Function
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Geometry.SymmetricSecant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The smooth extension of `(p s - p (1-s))/(2*s-1)`. -/
def secant (p : ℝ → E) (s : ℝ) : E :=
  hadamardFactor (fun t : ℝ => p t - p (1-t)) (1/2) s (1/2)

theorem smooth {p : ℝ → E} (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (secant p) := by
  have hh : ContDiff ℝ ∞ (fun t : ℝ => p t - p (1-t)) :=
    hp.sub (hp.comp (contDiff_const.sub contDiff_id))
  exact (hh.contDiff_hadamardFactor _ (1/2)).clm_apply contDiff_const

theorem difference {p : ℝ → E} (hp : ContDiff ℝ ∞ p) (s : ℝ) :
    p s - p (1-s) = (2*s-1) • secant p s := by
  let h : ℝ → E := fun t => p t - p (1-t)
  have hh : ContDiff ℝ ∞ h := hp.sub (hp.comp (contDiff_const.sub contDiff_id))
  have hzero : h (1/2) = 0 := by norm_num [h]
  have hd := ContDiff.sub_eq_hadamardFactor_apply h (hh.of_le (by norm_num)) (1/2) s
  rw [hzero, sub_zero] at hd
  calc
    p s - p (1-s) = hadamardFactor h (1/2) s (s-1/2) := hd
    _ = hadamardFactor h (1/2) s ((2*s-1) • (1/2 : ℝ)) := by
      congr 1
      simp only [smul_eq_mul]
      ring
    _ = (2*s-1) • secant p s := by rw [map_smul]; rfl

theorem midpoint {p : ℝ → E} (hp : ContDiff ℝ ∞ p) :
    secant p (1/2) = deriv p (1/2) := by
  have hd : HasDerivAt p (deriv p (1/2)) (1/2) :=
    (hp.differentiable (by norm_num) (1/2)).hasDerivAt
  have hr : HasDerivAt (fun s : ℝ => 1-s) (-1) (1/2) := by
    convert (hasDerivAt_id (1/2 : ℝ)).const_sub (1 : ℝ) using 1
    rfl
  have hrp : HasDerivAt (fun s : ℝ => p (1-s)) ((-1 : ℝ) • deriv p (1/2)) (1/2) := by
    have hdc : HasDerivAt p (deriv p (1/2)) (1-(1/2 : ℝ)) := by convert hd using 1; norm_num
    exact hdc.scomp (1/2) hr
  have hh : HasDerivAt (fun t : ℝ => p t - p (1-t))
      (deriv p (1/2) - (-1 : ℝ) • deriv p (1/2)) (1/2) := by
    convert hd.sub hrp using 1
  rw [secant, hadamardFactor_self, hh.hasFDerivAt.fderiv]
  change (1/2 : ℝ) • (deriv p (1/2) - (-1 : ℝ) • deriv p (1/2)) = deriv p (1/2)
  module

theorem reflected {p : ℝ → E} (hp : ContDiff ℝ ∞ p) (s : ℝ) :
    secant p (1-s) = secant p s := by
  by_cases hs : s = 1/2
  · subst s
    norm_num
  have hc : (2*s-1) ≠ 0 := by intro h; apply hs; linarith
  have he : (2*s-1) • secant p (1-s) = (2*s-1) • secant p s := by
    calc
      (2*s-1) • secant p (1-s) = -((2*(1-s)-1) • secant p (1-s)) := by
        rw [← neg_smul]
        congr 1
        ring
      _ = -(p (1-s) - p (1-(1-s))) := by rw [difference hp (1-s)]
      _ = p s - p (1-s) := by
        rw [show 1-(1-s) = s by ring]
        abel
      _ = (2*s-1) • secant p s := difference hp s
  have hi := congrArg (fun v : E => (2*s-1)⁻¹ • v) he
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hi

theorem eq_inv_smul {p : ℝ → E} (hp : ContDiff ℝ ∞ p) {s : ℝ} (hs : s ≠ 1/2) :
    secant p s = (2*s-1)⁻¹ • (p s - p (1-s)) := by
  have hc : (2*s-1) ≠ 0 := by intro h; apply hs; linarith
  rw [difference hp s, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem ne_zero_of_values_ne {p : ℝ → E} (hp : ContDiff ℝ ∞ p) {s : ℝ}
    (hne : p s ≠ p (1-s)) : secant p s ≠ 0 := by
  intro h
  have hd := difference hp s
  rw [h, smul_zero] at hd
  exact hne (sub_eq_zero.mp hd)

theorem ne_zero_of_injOn {p : ℝ → E} (hp : ContDiff ℝ ∞ p) {D : Set ℝ}
    (hinj : InjOn p D) (hmid : deriv p (1/2) ≠ 0) {s : ℝ}
    (hs : s ∈ D) (href : 1-s ∈ D) : secant p s ≠ 0 := by
  by_cases hc : s = 1/2
  · subst s
    simpa only [midpoint hp] using hmid
  apply ne_zero_of_values_ne hp
  intro h
  have he := hinj hs href h
  apply hc
  linarith

theorem ne_zero_on_Icc {p : ℝ → E} (hp : ContDiff ℝ ∞ p)
    (hinj : InjOn p (Icc (0 : ℝ) 1)) (hmid : deriv p (1/2) ≠ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : secant p s ≠ 0 :=
  ne_zero_of_injOn hp hinj hmid hs ⟨by linarith [hs.2], by linarith [hs.1]⟩

end KnotHolonomy.Geometry.SymmetricSecant
