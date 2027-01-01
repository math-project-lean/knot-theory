import CoarseDeriv036
import DiracData036

noncomputable section

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def frameTest (Ω : Plane [⋀^Fin 4]→L[ℝ] ℝ) (D : TangentMat) : Prop :=
  0 < Ω (EuclideanSpace.basisFun (Fin 4) ℝ) * D.det

private theorem frame_value (Ω : Plane [⋀^Fin 4]→L[ℝ] ℝ) (L : TangentMat) :
    Ω (fun i => L (unit i)) = Ω (EuclideanSpace.basisFun (Fin 4) ℝ) * L.det := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v : Fin 4 → Plane := fun i => L (unit i)
  have hv : Ω v = Ω e * e.det v := by
    have h := AlternatingMap.eq_smul_basis_det e Ω.toAlternatingMap
    have hEval := congrArg (fun F : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ => F v) h
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at hEval
    exact hEval
  have hd : e.det v = L.det := by
    have h := Module.Basis.det_comp e L.toLinearMap (⇑e)
    rw [Module.Basis.det_self, mul_one] at h
    have he : v = L.toLinearMap ∘ ⇑e := by
      funext i
      change L (unit i) = L (e i)
      simp only [unit,e,OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact (congrArg (fun w => e.det w) he).trans h
  exact hv.trans (congrArg (fun r : ℝ => Ω e * r) hd)

private theorem tangent_det_comp (D L : TangentMat) : (D.comp L).det = D.det * L.det :=
  LinearMap.det_comp D.toLinearMap L.toLinearMap

private theorem frame_test_of_det_ne (Ω : Plane [⋀^Fin 4]→L[ℝ] ℝ) (D L : TangentMat)
    (hL : L.det ≠ 0) :
    frameTest Ω D ↔ 0 < Ω (fun i => L (unit i)) * (D.comp L).det := by
  have hSq : 0 < L.det ^ 2 := by
    rw [← sq_abs]
    exact pow_pos (abs_pos.mpr hL) 2
  let w := Ω (EuclideanSpace.basisFun (Fin 4) ℝ)
  unfold frameTest
  rw [frame_value, tangent_det_comp]
  change 0 < w * D.det ↔ 0 < (w * L.det) * (D.det * L.det)
  have h : (w * L.det) * (D.det * L.det) = (w * D.det) * L.det ^ 2 := by ring
  rw [h]
  exact (mul_pos_iff_of_pos_right hSq).symm

theorem frame_test_iff (Ω : Plane [⋀^Fin 4]→L[ℝ] ℝ) (D L : TangentMat)
    (hL : Function.Bijective L) :
    frameTest Ω D ↔ 0 < Ω (fun i => L (unit i)) * (D.comp L).det :=
  frame_test_of_det_ne Ω D L (LinearEquiv.ofBijective L.toLinearMap hL).isUnit_det'.ne_zero

theorem frame_test_positive (Ω : Plane [⋀^Fin 4]→L[ℝ] ℝ) (D L : TangentMat)
    (h : frameTest Ω D) (hp : 0 < Ω (fun i => L (unit i))) : 0 < (D.comp L).det := by
  have hL : L.det ≠ 0 := by
    intro hz
    rw [frame_value, hz, mul_zero] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  exact (mul_pos_iff_of_pos_left hp).mp ((frame_test_of_det_ne Ω D L hL).mp h)

theorem frame_test_transfer (Ω : Plane [⋀^Fin 4]→L[ℝ] ℝ) (D E P : TangentMat)
    (he : E = P.comp D) (hp : 0 < P.det) : frameTest Ω D ↔ frameTest Ω E := by
  let w := Ω (EuclideanSpace.basisFun (Fin 4) ℝ)
  unfold frameTest
  rw [he, tangent_det_comp]
  change 0 < w * D.det ↔ 0 < w * (P.det * D.det)
  have h : w * (P.det * D.det) = (w * D.det) * P.det := by ring
  rw [h]
  exact (mul_pos_iff_of_pos_right hp).symm

#print axioms frameTest
#print axioms frame_test_iff
#print axioms frame_test_positive
#print axioms frame_test_transfer

end Knot036.Chart

end

