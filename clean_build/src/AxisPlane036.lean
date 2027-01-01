import SectorMoments
import TurnBounds036
import AxisRotation036
import TravelBounds036
import TravelAt036
import FrameTwin036

noncomputable section

namespace Knot036.Chart

open Gaussian Real

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open private normal_coords plane_sq_four from AxisRotation036

private theorem normal_units (v : Plane) (x y : ℝ)
    (h : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = x ∧ v 3 = y) :
    v = x • unit 2 + y • unit 3 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  apply PiLp.ext
  intro i
  change v i = (x • unit 2 + y • unit 3) i
  fin_cases i <;> norm_num [unit, EuclideanSpace.single_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, h₀, h₁, h₂, h₃]
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem axis_plane (R : Frame4) (a : ℝ) (ha : 0 < a)
    (h₂ : R (unit 2) = a • unit 2) (h₃ : R (unit 3) = a • unit 3)
    (δ : TangentMat) (c s : ℝ) (hr : planeMatrix δ = rot c s) (hu : c ^ 2 + s ^ 2 = 1)
    (z : Axis2) :
    let n := axisNorm z
    let p := δ n - n
    let w := a⁻¹ • z
    let A := (c - 1) * w 0 - s * w 1
    let B := s * w 0 + (c - 1) * w 1
    n = w 0 • R (unit 2) + w 1 • R (unit 3) ∧
      p = A • R (unit 2) + B • R (unit 3) ∧
      A * w 1 - B * w 0 = -s * planeQuadratic w.ofLp ∧
      gauss4 (R.symm p) = planeGaussian ((1 - c) / 2) w.ofLp := by
  dsimp only
  let n := axisNorm z
  let p := δ n - n
  let w := a⁻¹ • z
  let A := (c - 1) * w 0 - s * w 1
  let B := s * w 0 + (c - 1) * w 1
  change n = w 0 • R (unit 2) + w 1 • R (unit 3) ∧
    p = A • R (unit 2) + B • R (unit 3) ∧
    A * w 1 - B * w 0 = -s * planeQuadratic w.ofLp ∧
    gauss4 (R.symm p) = planeGaussian ((1 - c) / 2) w.ofLp
  have hZ (i : Fin 2) : z i = a * w i := by
    change z i = a * (a⁻¹ • z) i
    rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hN : n 0 = 0 ∧ n 1 = 0 ∧ n 2 = z 0 ∧ n 3 = z 1 := normal_coords z
  have hn : n = w 0 • R (unit 2) + w 1 • R (unit 3) := by
    calc
      _ = z 0 • unit 2 + z 1 • unit 3 := normal_units n (z 0) (z 1) hN
      _ = _ := by rw [h₂, h₃, smul_smul, smul_smul, mul_comm (w 0) a, mul_comm (w 1) a,
        ← hZ 0, ← hZ 1]
  obtain ⟨hδ₀, hδ₁, hδ₂, hδ₃⟩ := rot_action δ c s hr n
  have hP : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = a * A ∧ p 3 = a * B := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [p, PiLp.sub_apply, hδ₀, sub_self]
    · simp only [p, PiLp.sub_apply, hδ₁, sub_self]
    · simp only [p, PiLp.sub_apply, hδ₂, hN.2.2.1, hN.2.2.2, hZ, A]
      ring
    · simp only [p, PiLp.sub_apply, hδ₃, hN.2.2.1, hN.2.2.2, hZ, B]
      ring
  have hp : p = A • R (unit 2) + B • R (unit 3) := by
    calc
      _ = (a * A) • unit 2 + (a * B) • unit 3 := normal_units p (a * A) (a * B) hP
      _ = _ := by rw [h₂, h₃, smul_smul, smul_smul, mul_comm A a, mul_comm B a]
  have hQuad : planeQuadratic w.ofLp = w 0 ^ 2 + w 1 ^ 2 := by
    simp only [planeQuadratic, Fin.sum_univ_two]
  refine ⟨hn, hp, ?_, ?_⟩
  · rw [hQuad]
    dsimp only [A, B]
    ring
  have hInverse : R.symm p = A • unit 2 + B • unit 3 := by
    simp only [hp, map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  have hNorm : ‖R.symm p‖ ^ 2 = A ^ 2 + B ^ 2 := by
    rw [hInverse, plane_sq_four]
    norm_num [unit, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hSq : A ^ 2 + B ^ 2 = 2 * (1 - c) * (w 0 ^ 2 + w 1 ^ 2) := by
    calc
      _ = (c ^ 2 + s ^ 2 - 2 * c + 1) * (w 0 ^ 2 + w 1 ^ 2) := by
        dsimp only [A, B]
        ring
      _ = _ := by rw [hu]; ring
  simp only [gauss4, planeGaussian, hNorm, hSq, hQuad]
  congr 1
  ring

#print axioms Knot036.Chart.axis_plane

end Knot036.Chart
