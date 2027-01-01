import PlaneBell
import WindowContinuity
import VectorSchur

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9600

open Filter Topology Set MeasureTheory

namespace Knot036.Chart

open Knot036.ShortIndex
open private l2_norm_sq_integral from ColumnMap

theorem gaussian_bounds {K : Set Plane} {F : Kernel} (hf : Confined K F)
    (β : ℝ → ℝ) (hβ : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ β t)
    (c M : ℝ) (hc : 0 < c) (hm : 0 ≤ M)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y z, ‖F t y z‖ ≤ M * β t / t ^ 2 * bell c t y z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖hf.columns.atTime 0 t‖ ≤ C * β t ∧
      ∀ y, ‖bin (F t y)‖ ≤ C * β t / t ∧
        (∫ z, ‖F t y z‖) ≤ C * β t ∧
        ∀ z, ‖F t y z‖ ≤ C * β t / t ^ 2 := by
  obtain ⟨B, hB, hBell⟩ := bell_estimate c hc
  let L := 1 + B + Real.sqrt B
  let C := M * L
  have hSqB := Real.sqrt_nonneg B
  have hLB : B ≤ L := by dsimp [L]; linarith
  have hLSqB : Real.sqrt B ≤ L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hC₀ : 0 ≤ C := mul_nonneg hm (zero_le_one.trans hL1)
  have hCB : M * B ≤ C := mul_le_mul_of_nonneg_left hLB hm
  have hCSq : M * Real.sqrt B ≤ C := mul_le_mul_of_nonneg_left hLSqB hm
  have hCM : M ≤ C := (mul_one M).symm.le.trans (mul_le_mul_of_nonneg_left hL1 hm)
  refine ⟨C, hC₀, fun t ht => ?_⟩
  let u := M * β t / t ^ 2
  let k (y z : Plane) := u * bell c t y z
  have hβ₀ := hβ t ht
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hm hβ₀) (sq_nonneg t)
  have hk₀ (y z : Plane) : 0 ≤ k y z := mul_nonneg hu (bell_pos c t y z).le
  have hkInt (y : Plane) : Integrable (k y) volume := ((hBell t ht.1 y).1).const_mul u
  have hkMass (y : Plane) : (∫ z, k y z) ≤ C * β t := by
    calc
      _ = u * ∫ z, bell c t y z := integral_const_mul _ _
      _ ≤ u * (B * t ^ 2) := mul_le_mul_of_nonneg_left (hBell t ht.1 y).2.1 hu
      _ = (M * B) * β t := by dsimp [u]; field_simp [ht.1.ne'] <;> ring
      _ ≤ C * β t := mul_le_mul_of_nonneg_right hCB hβ₀
  have hRow (y : Plane) : Integrable (k y) volume ∧ (∫ z, |k y z|) ≤ C * β t := by
    refine ⟨hkInt y, ?_⟩
    simp only [abs_of_nonneg (hk₀ y _)]
    exact hkMass y
  have hCol (z : Plane) : Integrable (fun y => k y z) volume ∧ (∫ y, |k y z|) ≤ C * β t := by
    have hSwap : (fun y => k y z) = k z := by
      funext y
      exact congrArg (fun b : ℝ => u * b) (bell_swap c t y z)
    have hAbs : (fun y => |k y z|) = (fun y => |k z y|) :=
      congrArg (fun f : Plane → ℝ => fun y => |f y|) hSwap
    rw [hSwap, hAbs]
    exact hRow z
  have hKernel : ∀ᵐ y ∂(volume : Measure Plane), ∀ᵐ z ∂(volume : Measure Plane),
      ‖bin (F t y) z‖ ≤ |k y z| := by
    refine ae_of_all _ (fun y => ?_)
    filter_upwards [hf.section_rep t ht.1 y] with z hz
    rw [hz, abs_of_nonneg (hk₀ y z)]
    exact h t ht y z
  have hk : Measurable (fun p : Plane × Plane => k p.1 p.2) :=
    (continuous_const.mul (bell_joint c t)).measurable
  have hOp : ‖hf.columns.atTime 0 t‖ ≤ C * β t := by
    rw [hf.columns.at_pos 0 t ht.1]
    exact vector_schur (volume : Measure Plane) (volume : Measure Plane)
      (fun y => bin (F t y)) (hf.columns_mem t ht.1) k hk hKernel (C * β t)
      (mul_nonneg hC₀ hβ₀) (ae_of_all _ hRow) (ae_of_all _ hCol)
  refine ⟨hOp, fun y => ?_⟩
  have hRead : ‖bin (F t y)‖ ^ 2 = ∫ z, ‖F t y z‖ ^ 2 := by
    rw [l2_norm_sq_integral (bin (F t y))]
    apply integral_congr_ae
    filter_upwards [hf.section_rep t ht.1 y] with z hz
    rw [hz]
  have hF₂ : Integrable (fun z => ‖F t y z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hf.centre t ht.1 y).aestronglyMeasurable).mp
      (hf.section_mem t ht.1 y)
  have hL2 : ‖bin (F t y)‖ ≤ (M * Real.sqrt B) * β t / t := by
    apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg hm hSqB) hβ₀) ht.1.le)).mp
    calc
      ‖bin (F t y)‖ ^ 2 = ∫ z, ‖F t y z‖ ^ 2 := hRead
      _ ≤ ∫ z, u ^ 2 * bell c t y z ^ 2 := by
        refine integral_mono hF₂ ((hBell t ht.1 y).2.2.1.const_mul (u ^ 2)) (fun z => ?_)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h t ht y z) 2
      _ = u ^ 2 * ∫ z, bell c t y z ^ 2 := integral_const_mul _ _
      _ ≤ u ^ 2 * (B * t ^ 2) := mul_le_mul_of_nonneg_left (hBell t ht.1 y).2.2.2 (sq_nonneg u)
      _ = (u * (Real.sqrt B * t)) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hB.le]
      _ = ((M * Real.sqrt B) * β t / t) ^ 2 := by
        congr 1
        dsimp [u]
        field_simp [ht.1.ne'] <;> ring
  have hNormInt : Integrable (fun z => ‖F t y z‖) volume := by
    refine (hkInt y).mono' ((hf.centre t ht.1 y).norm.aestronglyMeasurable) (ae_of_all _ (fun z => ?_))
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact h t ht y z
  exact ⟨hL2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCSq hβ₀) ht.1.le),
    (integral_mono hNormInt (hkInt y) (h t ht y)).trans (hkMass y),
    fun z => (h t ht y z).trans
      (((mul_le_mul_of_nonneg_left (bell_le_one c t hc ht.1 y z) hu).trans_eq (mul_one u)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCM hβ₀) (sq_nonneg t)))⟩

#print axioms gaussian_bounds

end Knot036.Chart
end
