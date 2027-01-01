import OrientationTest036
import SurfaceSplit036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Knot036.Chart

theorem pair_sign (Ω : Plane [⋀^Fin 4]→L[ℝ] ℝ)
    (P : (Axis2 × Axis2) ≃L[ℝ] Plane) (C : Plane ≃L[ℝ] (Axis2 × Axis2))
    (R : Frame4) (B : (Axis2 × Axis2) ≃L[ℝ] (Axis2 × Axis2))
    (hP : 0 < Ω (fun i => C.symm (P.symm (unit i))))
    (hR : 0 < Ω (fun i => R.symm (unit i))) :
    SignType.sign ((((P.symm.trans B).trans C.symm).trans R).toLinearMap.det) =
      SignType.sign B.toLinearMap.det := by
  let L : Frame4 := P.symm.trans C.symm
  let F : Frame4 := L.trans R
  let J : Frame4 := (P.symm.trans B).trans P
  have hIdentity : R.toContinuousLinearMap.comp R.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ Plane := by
    apply ContinuousLinearMap.ext
    intro x
    exact R.apply_symm_apply x
  have hTest : frameTest Ω R.toContinuousLinearMap := by
    apply (frame_test_iff Ω R.toContinuousLinearMap R.symm.toContinuousLinearMap
      R.symm.bijective).2
    rw [hIdentity]
    change 0 < Ω (fun i => R.symm (unit i)) *
      LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)
    rw [LinearMap.det_id, mul_one]
    exact hR
  have hF : 0 < F.toLinearMap.det :=
    frame_test_positive Ω R.toContinuousLinearMap L.toContinuousLinearMap hTest hP
  have hJ : J.toLinearMap.det = B.toLinearMap.det := by
    change LinearMap.det (P.toLinearMap.comp (B.toLinearMap.comp P.symm.toLinearMap)) = _
    exact LinearMap.det_conj B.toLinearMap P.toLinearEquiv
  have hFull : (((P.symm.trans B).trans C.symm).trans R).toLinearMap =
      F.toLinearMap.comp J.toLinearMap := by
    apply LinearMap.ext
    intro x
    change R (C.symm (B (P.symm x))) = R (C.symm (P.symm (P (B (P.symm x)))))
    rw [P.symm_apply_apply]
  rw [hFull, LinearMap.det_comp, hJ]
  rcases lt_trichotomy B.toLinearMap.det 0 with hneg | hzero | hpos
  · rw [sign_eq_neg_one_iff.mpr (mul_neg_of_pos_of_neg hF hneg), sign_eq_neg_one_iff.mpr hneg]
  · rw [hzero, mul_zero]
  · rw [sign_eq_one_iff.mpr (mul_pos hF hpos), sign_eq_one_iff.mpr hpos]

#print axioms pair_sign

end Knot036.Chart

end
