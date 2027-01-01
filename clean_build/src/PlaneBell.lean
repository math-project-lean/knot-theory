import LocalPair
import GaussianMass
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1370000

open MeasureTheory Filter
open scoped BigOperators

namespace Knot036.Chart

def bell (c t : ℝ) (y z : Plane) : ℝ :=
  Real.exp (-(c * ‖z - y‖ ^ 2) / t)

theorem bell_pos (c t : ℝ) (y z : Plane) : 0 < bell c t y z :=
  Real.exp_pos _

theorem bell_le_one (c t : ℝ) (hc : 0 < c) (ht : 0 < t) (y z : Plane) :
    bell c t y z ≤ 1 := by
  rw [bell, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hc.le (sq_nonneg _))) ht.le)

theorem bell_swap (c t : ℝ) (y z : Plane) : bell c t y z = bell c t z y := by
  simp only [bell, norm_sub_rev z y]

theorem bell_joint (c t : ℝ) : Continuous (fun p : Plane × Plane => bell c t p.1 p.2) :=
  Real.continuous_exp.comp
    (((continuous_const.mul ((continuous_snd.sub continuous_fst).norm.pow 2)).neg).div_const t)

private theorem radial_mass (a : ℝ) (ha : 0 < a) :
    Integrable (fun z : Plane => Real.exp (-a * ‖z‖ ^ 2)) volume ∧
      (∫ z : Plane, Real.exp (-a * ‖z‖ ^ 2)) = (Real.pi / a) ^ 2 := by
  let e : (Fin 4 → ℝ) ≃ᵐ Plane := MeasurableEquiv.toLp 2 _
  let f (z : Plane) := Real.exp (-a * ‖z‖ ^ 2)
  let q (z : Fin 4 → ℝ) := Real.exp (-a * ∑ i, z i ^ 2)
  have hMeasure : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin 4)
  have hRead : f ∘ e = q := by
    funext z
    have hNorm : ‖e z‖ ^ 2 = ∑ i, z i ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      change (∑ i : Fin 4, ‖z i‖ ^ 2) = ∑ i, z i ^ 2
      simp only [Real.norm_eq_abs, sq_abs]
    exact congrArg (fun s : ℝ => Real.exp (-a * s)) hNorm
  have hInt : Integrable (f ∘ e) volume := by
    rw [hRead]
    exact Knot036.Gaussian.gaussian_integrable a ha
  refine ⟨(hMeasure.integrable_comp_emb e.measurableEmbedding).mp hInt, ?_⟩
  calc
    _ = ∫ z : Fin 4 → ℝ, f (e z) :=
      (hMeasure.integral_comp e.measurableEmbedding f).symm
    _ = ∫ z : Fin 4 → ℝ, q z := congrArg (fun k : (Fin 4 → ℝ) → ℝ => ∫ z, k z) hRead
    _ = _ := Knot036.Gaussian.gaussian_integral a ha

theorem bell_estimate (c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t → ∀ y : Plane,
      Integrable (bell c t y) volume ∧ (∫ z, bell c t y z) ≤ B * t ^ 2 ∧
      Integrable (fun z => bell c t y z ^ 2) volume ∧
        (∫ z, bell c t y z ^ 2) ≤ B * t ^ 2 := by
  refine ⟨(Real.pi / c) ^ 2, pow_pos (div_pos Real.pi_pos hc) _, ?_⟩
  intro t ht y
  let f (z : Plane) := Real.exp (-(c / t) * ‖z‖ ^ 2)
  have hMass := radial_mass (c / t) (div_pos hc ht)
  have hRead : bell c t y = fun z => f (z - y) := by
    funext z
    simp only [bell, f]
    apply congrArg Real.exp
    ring
  have hi : Integrable (bell c t y) volume := by
    rw [hRead]
    exact (measurePreserving_sub_right (volume : Measure Plane) y).integrable_comp_of_integrable hMass.1
  have hScale : (∫ z, bell c t y z) = (Real.pi / c) ^ 2 * t ^ 2 := by
    rw [hRead, integral_sub_right_eq_self f y]
    change (∫ z : Plane, Real.exp (-(c / t) * ‖z‖ ^ 2)) = _
    rw [hMass.2]
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_pow]
  have hSq (z : Plane) : bell c t y z ^ 2 ≤ bell c t y z := by
    calc
      _ = bell c t y z * bell c t y z := pow_two _
      _ ≤ 1 * bell c t y z :=
        mul_le_mul_of_nonneg_right (bell_le_one c t hc ht y z) (bell_pos c t y z).le
      _ = _ := one_mul _
  have hMeas : AEStronglyMeasurable (fun z => bell c t y z ^ 2) volume := by
    simp only [pow_two]
    exact hi.aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hiSq : Integrable (fun z => bell c t y z ^ 2) volume := by
    refine hi.mono' hMeas (ae_of_all _ (fun z => ?_))
    exact (Real.norm_of_nonneg (sq_nonneg (bell c t y z))).trans_le (hSq z)
  exact ⟨hi, hScale.le, hiSq, (integral_mono hiSq hi hSq).trans hScale.le⟩

#print axioms bell
#print axioms bell_pos
#print axioms bell_le_one
#print axioms bell_swap
#print axioms bell_joint
#print axioms bell_estimate
end Knot036.Chart
