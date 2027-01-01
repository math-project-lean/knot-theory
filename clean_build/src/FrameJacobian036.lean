import MeridianMetric036
import FrameFacts036

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def axisDet (R : Frame4) : ℝ :=
  (R (unit 0) 0) * (R (unit 1) 1) - (R (unit 0) 1) * (R (unit 1) 0)

private theorem det_last_column {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : ℝ) (h : ∀ i, M i (Fin.last n) = if i = Fin.last n then a else 0) :
    M.det = a * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  have hOff (i : Fin n) : M i.castSucc (Fin.last n) = 0 := by
    rw [h, if_neg i.castSucc_ne_last]
  have hDiag : M (Fin.last n) (Fin.last n) = a := by rw [h, if_pos rfl]
  have hSign : (-1 : ℝ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul]
    norm_num
  rw [Matrix.det_succ_column M (Fin.last n), Fin.sum_univ_castSucc]
  simp only [hOff, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    hDiag, hSign, one_mul, Fin.succAbove_last]

theorem split_det (R : Frame4) (a : ℝ) (h : axisFrame R a) :
    (planeMatrix R.toContinuousLinearMap).det = axisDet R * a ^ 2 := by
  obtain ⟨_, h₂, h₃, _, _, _, _⟩ := h
  let M := planeMatrix R.toContinuousLinearMap
  let N : Matrix (Fin 3) (Fin 3) ℝ := M.submatrix Fin.castSucc Fin.castSucc
  let L : Matrix (Fin 2) (Fin 2) ℝ := N.submatrix Fin.castSucc Fin.castSucc
  have hCol (i j : Fin 4) (hv : R (unit j) = a • unit j) :
      M i j = if i = j then a else 0 := by
    change R (unit j) i = _
    rw [hv]
    simp only [PiLp.smul_apply, unit, EuclideanSpace.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  have hLast (i : Fin 4) : M i (Fin.last 3) = if i = Fin.last 3 then a else 0 :=
    hCol i 3 h₃
  have hNext (i : Fin 3) : N i (Fin.last 2) = if i = Fin.last 2 then a else 0 := by
    change M i.castSucc (Fin.last 2).castSucc = _
    have he : i.castSucc = (Fin.last 2).castSucc ↔ i = Fin.last 2 :=
      (Fin.castSucc_injective 3).eq_iff
    rw [hCol i.castSucc (Fin.last 2).castSucc h₂]
    simp only [he]
  have hRead : L.det = axisDet R := by
    calc
      L.det = L 0 0 * L 1 1 - L 0 1 * L 1 0 := Matrix.det_fin_two L
      _ = _ := by rw [mul_comm (L 0 1) (L 1 0)]; rfl
  change M.det = _
  calc
    M.det = a * N.det := det_last_column M a hLast
    _ = a * (a * L.det) := congrArg (fun z : ℝ => a * z) (det_last_column N a hNext)
    _ = _ := by rw [hRead]; ring

theorem axis_factor (R : Frame4) (a : ℝ) (h : axisFrame R a)
    (hp : 0 < (planeMatrix R.toContinuousLinearMap).det) :
    0 < axisDet R ∧ volumeFactor R * a ^ 2 * axisDet R = 1 := by
  have hd := split_det R a h
  have hv : volumeFactor R = ((planeMatrix R.toContinuousLinearMap).det)⁻¹ := by
    rw [volumeFactor, ← frame_det_matrix, abs_of_pos hp]
  constructor
  · by_contra! hn
    have hnonpos : (planeMatrix R.toContinuousLinearMap).det ≤ 0 := by
      rw [hd]
      exact mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg a)
    exact (not_lt_of_ge hnonpos) hp
  · calc
      volumeFactor R * a ^ 2 * axisDet R =
          ((planeMatrix R.toContinuousLinearMap).det)⁻¹ * (axisDet R * a ^ 2) := by
        rw [hv]
        ring
      _ = 1 := by rw [← hd, inv_mul_cancel₀ hp.ne']

#print axioms axisDet
#print axioms split_det
#print axioms axis_factor

end Knot036.Chart

end

