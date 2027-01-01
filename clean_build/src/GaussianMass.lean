import GaussianDecay
import ScaledPacket
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open MeasureTheory Filter
open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

private theorem gaussian_factor (b : ℝ) (x : Fin 4 → ℝ) :
    Real.exp (-b * ∑ i, x i ^ 2) = ∏ i, Real.exp (-b * x i ^ 2) := by
  rw [Finset.mul_sum, Real.exp_sum]

theorem gaussian_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : Fin 4 → ℝ => Real.exp (-b * ∑ i, x i ^ 2)) volume := by
  simp_rw [gaussian_factor]
  exact Integrable.fintype_prod (μ := fun _ : Fin 4 => (volume : Measure ℝ))
    (f := fun _ t => Real.exp (-b * t ^ 2)) (fun _ => integrable_exp_neg_mul_sq hb)

theorem gaussian_integral (b : ℝ) (hb : 0 < b) :
    (∫ x : Fin 4 → ℝ, Real.exp (-b * ∑ i, x i ^ 2) ∂volume) = (Real.pi / b) ^ 2 := by
  calc
    _ = (∫ x : Fin 4 → ℝ, ∏ i, Real.exp (-b * x i ^ 2) ∂volume) := by
      simp_rw [gaussian_factor]
    _ = (∫ t : ℝ, Real.exp (-b * t ^ 2) ∂volume) ^ 4 := by
      simpa only [Fintype.card_fin] using
        (integral_fintype_prod_volume_eq_pow (ι := Fin 4) (fun t : ℝ => Real.exp (-b * t ^ 2)))
    _ = ((Real.sqrt (Real.pi / b)) ^ 2) ^ 2 := by rw [integral_gaussian]; ring
    _ = _ := by rw [Real.sq_sqrt (div_nonneg Real.pi_pos.le hb.le)]

private theorem bell_eq_gaussian :
    bell = fun x : Fin 4 → ℝ => Real.exp (-(1 / 4 : ℝ) * ∑ i, x i ^ 2) := by
  funext x
  unfold bell
  congr 1
  ring

theorem bell_integrable : Integrable bell (volume : Measure (Fin 4 → ℝ)) := by
  rw [bell_eq_gaussian]
  exact gaussian_integrable (1 / 4) (by norm_num)

theorem bell_mass : (∫ x : Fin 4 → ℝ, bell x ∂volume) = (4 * Real.pi) ^ 2 := by
  rw [bell_eq_gaussian, gaussian_integral (1 / 4) (by norm_num)]
  ring

theorem packet_continuous (p : Poly) : Continuous (packet p) := by
  have hBell : Continuous bell := by unfold bell; fun_prop
  have he : Continuous (fun x : Fin 4 → ℝ => MvPolynomial.eval x p) := by
    refine MvPolynomial.induction_on (motive := fun q : Poly =>
      Continuous (fun x : Fin 4 → ℝ => MvPolynomial.eval x q)) p ?_ ?_ ?_
    · intro c
      simp only [MvPolynomial.eval_C]
      exact continuous_const
    · intro u v hu hv
      simp only [map_add]
      exact hu.add hv
    · intro u j hu
      simp only [map_mul,MvPolynomial.eval_X]
      exact hu.mul (continuous_apply j)
  exact hBell.mul he

theorem packet_integrable (p : Poly) : Integrable (packet p) (volume : Measure (Fin 4 → ℝ)) := by
  obtain ⟨C, _, hC⟩ := packet_decay p
  apply ((gaussian_integrable (1 / 8) (by norm_num)).const_mul C).mono'
    (packet_continuous p).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, show -(1 / 8 : ℝ) * (∑ i, x i ^ 2) = -(∑ i, x i ^ 2) / 8 by ring]
  exact hC x

theorem packet_sq_integrable (p : Poly) :
    Integrable (fun x => (packet p x) ^ 2) (volume : Measure (Fin 4 → ℝ)) := by
  obtain ⟨C, _, hC⟩ := packet_decay p
  apply ((gaussian_integrable (1 / 4) (by norm_num)).const_mul (C ^ 2)).mono'
    ((packet_continuous p).pow 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  let q := ∑ i, x i ^ 2
  have hExp : (Real.exp (-q / 8)) ^ 2 = Real.exp (-(1 / 4 : ℝ) * q) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (packet p x))]
  calc
    _ = |packet p x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * Real.exp (-q / 8)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
    _ = C ^ 2 * Real.exp (-(1 / 4 : ℝ) * q) := by rw [mul_pow, hExp]

theorem packet_memLp_one (p : Poly) : MemLp (packet p) 1 volume :=
  memLp_one_iff_integrable.mpr (packet_integrable p)

theorem packet_memLp_two (p : Poly) : MemLp (packet p) 2 volume :=
  (memLp_two_iff_integrable_sq (packet_continuous p).aestronglyMeasurable).mpr (packet_sq_integrable p)

private theorem coordinate_div (h : ℝ) (x : Fin 4 → ℝ) :
    (fun i => x i / h) = h⁻¹ • x := by
  funext i
  change x i / h = h⁻¹ * x i
  rw [div_eq_mul_inv, mul_comm]

private theorem integrable_rescale {f : (Fin 4 → ℝ) → ℝ} (hf : Integrable f volume)
    (h : ℝ) (hh : 0 < h) :
    Integrable (fun x : Fin 4 → ℝ => f (fun i => x i / h)) volume := by
  simpa only [coordinate_div] using
    (integrable_comp_smul_iff (volume : Measure (Fin 4 → ℝ)) f (inv_ne_zero hh.ne')).mpr hf

private theorem integral_rescale (f : (Fin 4 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h) :
    (∫ x : Fin 4 → ℝ, f (fun i => x i / h) ∂volume) =
      h ^ 4 * ∫ x : Fin 4 → ℝ, f x ∂volume := by
  simpa only [coordinate_div, Module.finrank_pi, Fintype.card_fin, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Fin 4 → ℝ)) f hh.le

theorem scaled_integrable (m : ℕ) (p : Poly) (h : ℝ) (hh : 0 < h) :
    Integrable (scaled m p h) (volume : Measure (Fin 4 → ℝ)) := by
  exact (integrable_rescale (packet_integrable p) h hh).const_mul (h ^ m / h ^ 4)

theorem scaled_abs_integrable (m : ℕ) (p : Poly) (h : ℝ) (hh : 0 < h) :
    Integrable (fun x => |scaled m p h x|) (volume : Measure (Fin 4 → ℝ)) :=
  (scaled_integrable m p h hh).abs

theorem scaled_sq_integrable (m : ℕ) (p : Poly) (h : ℝ) (hh : 0 < h) :
    Integrable (fun x => (scaled m p h x) ^ 2) (volume : Measure (Fin 4 → ℝ)) := by
  simpa only [scaled, mul_pow] using
    (integrable_rescale (packet_sq_integrable p) h hh).const_mul ((h ^ m / h ^ 4) ^ 2)

theorem integral_scaled (m : ℕ) (p : Poly) (h : ℝ) (hh : 0 < h) :
    (∫ x : Fin 4 → ℝ, scaled m p h x ∂volume) =
      h ^ m * ∫ x : Fin 4 → ℝ, packet p x ∂volume := by
  rw [show scaled m p h = (fun x => (h ^ m / h ^ 4) * packet p (fun i => x i / h)) from rfl,
    integral_const_mul, integral_rescale (packet p) h hh]
  field_simp [hh.ne'] <;> ring

theorem integral_abs_scaled (m : ℕ) (p : Poly) (h : ℝ) (hh : 0 < h) :
    (∫ x : Fin 4 → ℝ, |scaled m p h x| ∂volume) =
      h ^ m * ∫ x : Fin 4 → ℝ, |packet p x| ∂volume := by
  have hCoeff : 0 ≤ h ^ m / h ^ 4 := div_nonneg (pow_nonneg hh.le _) (pow_nonneg hh.le _)
  simp only [scaled, abs_mul, abs_of_nonneg hCoeff, integral_const_mul,
    integral_rescale (fun x => |packet p x|) h hh]
  field_simp [hh.ne'] <;> ring

theorem integral_sq_scaled (m : ℕ) (p : Poly) (h : ℝ) (hh : 0 < h) :
    (∫ x : Fin 4 → ℝ, (scaled m p h x) ^ 2 ∂volume) =
      (h ^ m / h ^ 2) ^ 2 * ∫ x : Fin 4 → ℝ, (packet p x) ^ 2 ∂volume := by
  simp only [scaled, mul_pow, integral_const_mul, integral_rescale (fun x => (packet p x) ^ 2) h hh]
  field_simp [hh.ne'] <;> ring

#print axioms gaussian_integrable
#print axioms gaussian_integral
#print axioms bell_integrable
#print axioms bell_mass
#print axioms packet_integrable
#print axioms packet_sq_integrable
#print axioms packet_memLp_one
#print axioms packet_memLp_two
#print axioms scaled_integrable
#print axioms scaled_abs_integrable
#print axioms scaled_sq_integrable
#print axioms integral_scaled
#print axioms integral_abs_scaled
#print axioms integral_sq_scaled

end Knot036.Gaussian
end
