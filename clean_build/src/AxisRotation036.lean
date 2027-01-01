import RotatedSpin
import SurfaceSplit036

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private def rotCoords (c s : ℝ) (v : Plane) : Fin 4 → ℝ :=
  ![v 0, v 1, c * v 2 - s * v 3, s * v 2 + c * v 3]

private theorem rot_sum (c s : ℝ) (v : Plane) (i : Fin 4) :
    (∑ j : Fin 4, rot c s i j * v j) = rotCoords c s v i := by
  fin_cases i <;>
    norm_num [rotCoords, rot, Gaussian.P, Gaussian.H, diracPairFirst, diracPairSecond,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four] <;> ring

theorem rot_action (δ : TangentMat) (c s : ℝ) (h : planeMatrix δ = rot c s) (v : Plane) :
    δ v 0 = v 0 ∧ δ v 1 = v 1 ∧ δ v 2 = c * v 2 - s * v 3 ∧
      δ v 3 = s * v 2 + c * v 3 := by
  have ha (i : Fin 4) : δ v i = rotCoords c s v i := by
    rw [planeMatrix_action δ v i, h, rot_sum]
  exact ⟨ha 0, ha 1, ha 2, ha 3⟩

theorem rot_of_action (δ : TangentMat) (c s : ℝ)
    (h : ∀ v : Plane, δ v 0 = v 0 ∧ δ v 1 = v 1 ∧ δ v 2 = c * v 2 - s * v 3 ∧
      δ v 3 = s * v 2 + c * v 3) :
    planeMatrix δ = rot c s := by
  have ha (v : Plane) (i : Fin 4) : δ v i = rotCoords c s v i := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h v
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  ext i j
  change δ (unit j) i = rot c s i j
  rw [ha (unit j) i, ← rot_sum c s (unit j) i]
  simp [unit, EuclideanSpace.single_apply, mul_ite]

private theorem base_zero₂ (x : Axis2) : axisBase x 2 = 0 := by
  change join2 x 0 (Fin.natAdd 2 (0 : Fin 2)) = 0
  simp only [join2_right, PiLp.zero_apply]

private theorem base_zero₃ (x : Axis2) : axisBase x 3 = 0 := by
  change join2 x 0 (Fin.natAdd 2 (1 : Fin 2)) = 0
  simp only [join2_right, PiLp.zero_apply]

theorem rot_base (δ : TangentMat) (c s : ℝ) (h : planeMatrix δ = rot c s) (x : Axis2) :
    δ (axisBase x) = axisBase x := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := rot_action δ c s h (axisBase x)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · change δ (axisBase x) 2 = axisBase x 2
    simpa only [base_zero₂, base_zero₃, mul_zero, sub_zero] using h₂
  · change δ (axisBase x) 3 = axisBase x 3
    simpa only [base_zero₂, base_zero₃, mul_zero, add_zero] using h₃

private theorem normal_coords (z : Axis2) :
    axisNorm z 0 = 0 ∧ axisNorm z 1 = 0 ∧ axisNorm z 2 = z 0 ∧ axisNorm z 3 = z 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change join2 0 z (Fin.castAdd 2 (0 : Fin 2)) = 0
    simp only [join2_left, PiLp.zero_apply]
  · change join2 0 z (Fin.castAdd 2 (1 : Fin 2)) = 0
    simp only [join2_left, PiLp.zero_apply]
  · change join2 0 z (Fin.natAdd 2 (0 : Fin 2)) = z 0
    exact join2_right 0 z 0
  · change join2 0 z (Fin.natAdd 2 (1 : Fin 2)) = z 1
    exact join2_right 0 z 1

private theorem plane_sq_four (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]

private theorem axis_sq_two (z : Axis2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]

theorem rot_norm_sq (δ : TangentMat) (c s : ℝ) (h : planeMatrix δ = rot c s)
    (hu : c ^ 2 + s ^ 2 = 1) (z : Axis2) :
    ‖δ (axisNorm z) - axisNorm z‖ ^ 2 = 2 * (1 - c) * ‖z‖ ^ 2 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := rot_action δ c s h (axisNorm z)
  obtain ⟨z₀, z₁, z₂, z₃⟩ := normal_coords z
  rw [plane_sq_four, axis_sq_two]
  simp only [PiLp.sub_apply, h₀, h₁, h₂, h₃, sub_self, z₂, z₃,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  calc
    _ = (c ^ 2 + s ^ 2 - 2 * c + 1) * (z 0 ^ 2 + z 1 ^ 2) := by ring
    _ = _ := by rw [hu]; ring

theorem rot_gap (δ : TangentMat) (c s : ℝ) (h : planeMatrix δ = rot c s)
    (hu : c ^ 2 + s ^ 2 = 1) (hc : c < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ z : Axis2, a * ‖z‖ ≤ ‖δ (axisNorm z) - axisNorm z‖ := by
  have hpos : 0 < 2 * (1 - c) := mul_pos (by norm_num) (sub_pos.mpr hc)
  let a := Real.sqrt (2 * (1 - c))
  have ha : 0 < a := Real.sqrt_pos.mpr hpos
  refine ⟨a, ha, fun z => ?_⟩
  apply (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg z)) (norm_nonneg _)).mp
  have hsq : a ^ 2 = 2 * (1 - c) := Real.sq_sqrt hpos.le
  rw [mul_pow, hsq, rot_norm_sq δ c s h hu z]

#print axioms rot_action
#print axioms rot_of_action
#print axioms rot_base
#print axioms rot_norm_sq
#print axioms rot_gap

end Knot036.Chart

end

