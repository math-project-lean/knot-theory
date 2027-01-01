import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Knot036.Two

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

def pair_transverse (J : (E2 × E2) ≃L[ℝ] E4) (A B : E2 ≃L[ℝ] E2) :
    E4 ≃L[ℝ] E4 :=
  J.symm.trans ((A.prodCongr B).trans J)

theorem pair_transverse_read (J : (E2 × E2) ≃L[ℝ] E4) (A B : E2 ≃L[ℝ] E2)
    (v w : E2) : pair_transverse J A B (J (v, w)) = J (A v, B w) := by
  change J ((A.prodCongr B) (J.symm (J (v, w)))) = J (A v, B w)
  rw [J.symm_apply_apply] <;> rfl

theorem pair_transverse_det (J : (E2 × E2) ≃L[ℝ] E4) (A B : E2 ≃L[ℝ] E2)
    (ha : 0 < A.toLinearEquiv.toLinearMap.det) (hb : 0 < B.toLinearEquiv.toLinearMap.det) :
    0 < (pair_transverse J A B).toLinearEquiv.toLinearMap.det := by
  let D := A.toLinearEquiv.toLinearMap.prodMap B.toLinearEquiv.toLinearMap
  change 0 < LinearMap.det (J.toLinearEquiv.toLinearMap.comp
    (D.comp J.toLinearEquiv.symm.toLinearMap))
  rw [LinearMap.det_conj D J.toLinearEquiv]
  change 0 < (A.toLinearEquiv.toLinearMap.prodMap B.toLinearEquiv.toLinearMap).det
  rw [LinearMap.det_prodMap]
  exact mul_pos ha hb

#print axioms pair_transverse
#print axioms pair_transverse_read
#print axioms pair_transverse_det

end Knot036.Two

end
