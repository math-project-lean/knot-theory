import TransverseSlots036
import TurnPower036

noncomputable section

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem coarse_parity (n : ℕ) (E : TangentMat) (P Q : Axis2 →L[ℝ] Axis2)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : P.det ≠ 0)
    (hs : Q.det * P.det = |P.det|) (hQ : ∀ z, ‖Q z‖ = ‖z‖)
    (ht : ∀ z, E (axisBase z) = axisBase (P z))
    (hn : ∀ v, b • turnPower n Q (planeLast v) = a • planeLast (E v)) :
    0 < E.det := by
  let c : ℝ := a⁻¹ * b
  let L := turnPower n Q
  let B : Axis2 →L[ℝ] Axis2 := c • L
  have hNormal (z : Axis2) : planeLast (E (axisNorm z)) = B z := by
    have h := hn (axisNorm z)
    rw [planeLast_right] at h
    calc
      _ = a⁻¹ • (a • planeLast (E (axisNorm z))) := by
        rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      _ = B z := by rw [← h, smul_smul] <;> rfl
  have hUnit : ‖Q (axialBasis 0)‖ = 1 :=
    (hQ (axialBasis 0)).trans ((EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0)
  have hTurn : L.det = Q.det := turnPower_det n Q hUnit
  have hScale : B.det = c ^ 2 * L.det := by
    change LinearMap.det (c • L.toLinearMap) = c ^ 2 * LinearMap.det L.toLinearMap
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using LinearMap.det_smul c L.toLinearMap
  have hC : 0 < c := mul_pos (inv_pos.mpr ha) hb
  rw [column_parity P B E ht hNormal, hScale, hTurn]
  calc
    0 < c ^ 2 * |P.det| := mul_pos (pow_pos hC 2) (abs_pos.mpr hP)
    _ = P.det * (c ^ 2 * Q.det) := by rw [← hs]; ring

#print axioms coarse_parity

end Knot036.Chart

end

