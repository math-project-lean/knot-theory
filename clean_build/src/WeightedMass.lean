import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Ring

namespace Knot036.Excision

open MeasureTheory Set

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

private theorem integrable_cutoff_product {M : Type*} [MeasurableSpace M]
    (σ : Measure M) (e f : M → ℝ) (he : Integrable e σ) (he₀ : ∀ p, 0 ≤ e p)
    (hf : Measurable f) (hr : ∀ p, f p ∈ Icc (0 : ℝ) 1) :
    Integrable (fun p => f p * e p) σ := by
  refine he.mono' (hf.aestronglyMeasurable.mul he.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall (fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hr p).1 (he₀ p))]
  exact (mul_le_mul_of_nonneg_right (hr p).2 (he₀ p)).trans_eq (one_mul _)

/-- The squared cutoff preserves both integrability and nonnegativity. -/
theorem cutoff_square {M : Type*} [MeasurableSpace M]
    (σ : Measure M) (e f : M → ℝ) (he : Integrable e σ) (he₀ : ∀ p, 0 ≤ e p)
    (hf : Measurable f) (hr : ∀ p, f p ∈ Icc (0 : ℝ) 1) :
    Integrable (fun p => f p ^ 2 * e p) σ ∧ (∀ p, 0 ≤ f p ^ 2 * e p) := by
  have hSquare (p : M) : f p ^ 2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sq_nonneg _, ?_⟩
    calc
      f p ^ 2 = f p * f p := pow_two _
      _ ≤ 1 * f p := mul_le_mul_of_nonneg_right (hr p).2 (hr p).1
      _ = f p := one_mul _
      _ ≤ 1 := (hr p).2
  exact ⟨integrable_cutoff_product σ e (fun p => f p ^ 2) he he₀ (hf.pow_const 2) hSquare,
    fun p => mul_nonneg (sq_nonneg _) (he₀ p)⟩

/-- Interpolate the single-cutoff energy between the unweighted and squared-cutoff energies. -/
theorem cutoff_mass {M : Type*} [MeasurableSpace M] (σ : Measure M) (e f : M → ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : Integrable e σ) (he₀ : ∀ p, 0 ≤ e p) (hf : Measurable f)
    (hr : ∀ p, f p ∈ Set.Icc (0 : ℝ) 1)
    (hx : (∫ p, e p ∂σ) ≤ a ^ 2) (hy : (∫ p, f p ^ 2 * e p ∂σ) ≤ b ^ 2) :
    Integrable (fun p => f p * e p) σ ∧ (∫ p, f p * e p ∂σ) ≤ a*b := by
  have hLinearCut := integrable_cutoff_product σ e f he he₀ hf hr
  have hSquareCut := (cutoff_square σ e f he he₀ hf hr).1
  refine ⟨hLinearCut, ?_⟩
  let X : ℝ := ∫ p, e p ∂σ
  let Y : ℝ := ∫ p, f p ^ 2 * e p ∂σ
  let Z : ℝ := ∫ p, f p * e p ∂σ
  have hX : X ≤ a ^ 2 := hx
  have hY : Y ≤ b ^ 2 := hy
  have hZ : 0 ≤ Z := integral_nonneg (fun p => mul_nonneg (hr p).1 (he₀ p))
  change Z ≤ a*b
  by_cases ha₀ : a = 0
  · have hZX : Z ≤ X := integral_mono hLinearCut he (fun p =>
      (mul_le_mul_of_nonneg_right (hr p).2 (he₀ p)).trans_eq (one_mul _))
    simpa [ha₀] using hZX.trans hX
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha₀)
    have hExpand (p : M) :
        (Z - a^2 * f p)^2 * e p =
          (Z^2 * e p + (a^2)^2 * (f p^2 * e p)) - (2*Z*a^2) * (f p * e p) := by
      ring
    have hNonneg :
        0 ≤ ∫ p, (Z^2 * e p + (a^2)^2 * (f p^2 * e p)) - (2*Z*a^2) * (f p * e p) ∂σ := by
      apply integral_nonneg
      intro p
      change 0 ≤ (Z^2 * e p + (a^2)^2 * (f p^2 * e p)) - (2*Z*a^2) * (f p * e p)
      rw [← hExpand p]
      exact mul_nonneg (sq_nonneg _) (he₀ p)
    have hIntegral :
        (∫ p, (Z^2 * e p + (a^2)^2 * (f p^2 * e p)) - (2*Z*a^2) * (f p * e p) ∂σ) =
          Z^2 * X + (a^2)^2 * Y - (2*Z*a^2) * Z := by
      have haInt := he.const_mul (Z^2)
      have hbInt := hSquareCut.const_mul ((a^2)^2)
      have hcInt := hLinearCut.const_mul (2*Z*a^2)
      refine (integral_sub (haInt.add hbInt) hcInt).trans ?_
      refine (congrArg (fun v : ℝ => v - ∫ p, (2*Z*a^2) * (f p * e p) ∂σ)
        (integral_add haInt hbInt)).trans ?_
      simp only [integral_const_mul, X, Y, Z]
    have hTotal : 0 ≤ a^2 * ((a*b)^2 - Z^2) := calc
      0 ≤ Z^2 * X + (a^2)^2 * Y - (2*Z*a^2) * Z := hNonneg.trans_eq hIntegral
      _ ≤ Z^2 * a^2 + (a^2)^2 * b^2 - (2*Z*a^2) * Z :=
        sub_le_sub_right (add_le_add
          (mul_le_mul_of_nonneg_left hX (sq_nonneg Z))
          (mul_le_mul_of_nonneg_left hY (sq_nonneg (a^2)))) _
      _ = _ := by ring
    have hSq : Z^2 ≤ (a*b)^2 :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_right hTotal (pow_pos ha' 2))
    exact (sq_le_sq₀ hZ (mul_nonneg ha hb)).mp hSq

/-- Sum the two transported band estimates using the same interpolated energy. -/
theorem cutoff_mass_add {M : Type*} [MeasurableSpace M] (σ : Measure M) (e f : M → ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : Integrable e σ) (he₀ : ∀ p, 0 ≤ e p) (hf : Measurable f)
    (hr : ∀ p, f p ∈ Set.Icc (0 : ℝ) 1)
    (hx : (∫ p, e p ∂σ) ≤ a ^ 2) (hy : (∫ p, f p ^ 2 * e p ∂σ) ≤ b ^ 2)
    (u v c d : ℝ) (_hu₀ : 0 ≤ u) (_hv₀ : 0 ≤ v) (_hc : 0 ≤ c) (_hd : 0 ≤ d)
    (hu : u ≤ c^2 * (∫ p, f p * e p ∂σ)) (hv : v ≤ d^2 * (∫ p, f p * e p ∂σ)) :
    u+v ≤ (c^2+d^2)*a*b := by
  have hMass := (cutoff_mass σ e f a b ha hb he he₀ hf hr hx hy).2
  calc
    _ ≤ c^2*(a*b) + d^2*(a*b) := add_le_add
      (hu.trans (mul_le_mul_of_nonneg_left hMass (sq_nonneg c)))
      (hv.trans (mul_le_mul_of_nonneg_left hMass (sq_nonneg d)))
    _ = _ := by ring

#print axioms cutoff_square
#print axioms cutoff_mass
#print axioms cutoff_mass_add

end Knot036.Excision
