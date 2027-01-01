import BlockSign036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Knot036.Chart

theorem column_parity (A B : Axis2 →L[ℝ] Axis2) (M : TangentMat)
    (hs : ∀ v, M (axisBase v) = axisBase (A v))
    (hn : ∀ v, planeLast (M (axisNorm v)) = B v) :
    M.det = A.det * B.det := by
  have hFirst : firstBlock M = A := by
    apply ContinuousLinearMap.ext
    intro v
    change planeFirst (M (axisBase v)) = A v
    rw [hs, planeFirst_left]
  have hLast : lastBlock M = B := by
    apply ContinuousLinearMap.ext
    exact hn
  have hTri : ∀ v, M (axisBase v) = axisBase (firstBlock M v) := by
    simpa only [hFirst] using hs
  rw [blocks_det M hTri, hFirst, hLast]

theorem normal_slot_pos (A B P : Axis2 →L[ℝ] Axis2) (M : TangentMat)
    (hs : ∀ v, M (axisBase v) = axisBase (A v))
    (hn : ∀ v, planeLast (M (axisNorm v)) = B v)
    (hp : A.comp P = ContinuousLinearMap.id ℝ Axis2) (hm : 0 < M.det)
    (r : ℝ) (hr : 0 < r) :
    Function.Bijective (r • B : Axis2 →L[ℝ] Axis2) ∧
      0 < (r • B : Axis2 →L[ℝ] Axis2).det * P.det := by
  have hAP : A.det * P.det = 1 := by
    have h := congrArg (fun L : Axis2 →L[ℝ] Axis2 => L.det) hp
    change LinearMap.det (A.toLinearMap.comp P.toLinearMap) =
      LinearMap.det (LinearMap.id : Axis2 →ₗ[ℝ] Axis2) at h
    simpa only [LinearMap.det_comp, LinearMap.det_id] using h
  have hP0 : P.det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hAP
    exact zero_ne_one hAP
  have hPSq : 0 < P.det ^ 2 := by
    rw [← sq_abs]
    exact pow_pos (abs_pos.mpr hP0) 2
  have hAB : 0 < A.det * B.det := (column_parity A B M hs hn) ▸ hm
  have hBase : 0 < B.det * P.det := by
    calc
      0 < (A.det * B.det) * P.det ^ 2 := mul_pos hAB hPSq
      _ = (A.det * P.det) * (B.det * P.det) := by ring
      _ = _ := by rw [hAP, one_mul]
  have hScale : (r • B : Axis2 →L[ℝ] Axis2).det = r ^ 2 * B.det := by
    change LinearMap.det (r • B.toLinearMap) = r ^ 2 * LinearMap.det B.toLinearMap
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using LinearMap.det_smul r B.toLinearMap
  have hPos : 0 < (r • B : Axis2 →L[ℝ] Axis2).det * P.det := by
    rw [hScale, mul_assoc]
    exact mul_pos (pow_pos hr 2) hBase
  have hNe : (r • B : Axis2 →L[ℝ] Axis2).det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hPos
    exact (lt_irrefl (0 : ℝ)) hPos
  exact ⟨((r • B : Axis2 →L[ℝ] Axis2).toLinearMap.equivOfDetNeZero hNe).bijective, hPos⟩

#print axioms column_parity
#print axioms normal_slot_pos

end Knot036.Chart
