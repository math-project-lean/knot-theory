import ReferenceCount

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.Reentry983
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

theorem gauge_det (a : ℝ) :
    LinearMap.det (retained950NativeGauge a).toLinearEquiv.toLinearMap = axis953Sign a := by
  let e := original891SourceFrame.toLinearEquiv
  let f := (axis953Frame a).toLinearEquiv.toLinearMap
  change LinearMap.det (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) = _
  exact (LinearMap.det_conj f e).trans (axis953_frame_det a)

theorem gauge_symm_det (a : ℝ) :
    LinearMap.det (retained950NativeGauge a).symm.toLinearEquiv.toLinearMap = axis953Sign a := by
  have hProd := (retained950NativeGauge a).toLinearEquiv.det_mul_det_symm
  change LinearMap.det (retained950NativeGauge a).toLinearEquiv.toLinearMap *
    LinearMap.det (retained950NativeGauge a).symm.toLinearEquiv.toLinearMap = 1 at hProd
  rw [gauge_det a] at hProd
  have hSq := axis953_sign_sq a
  have hne : axis953Sign a ≠ 0 := by
    intro h
    rw [h, zero_mul] at hSq
    exact zero_ne_one hSq
  exact mul_left_cancel₀ hne (hProd.trans hSq.symm)

theorem gauge_density (a r : ℝ) (h : 0 < axis953Sign a * r) :
    nativeScalarOrientationSign r = axis953Sign a := by
  by_cases ha : a < 0
  · have hn : 0 < -r := by
      simpa only [axis953Sign, if_pos ha, neg_one_mul] using h
    have hr : r < 0 := neg_pos.mp hn
    simp only [axis953Sign, if_pos ha, nativeScalarOrientationSign, if_neg (not_lt.mpr hr.le)]
  · have hr : 0 < r := by
      simpa only [axis953Sign, if_neg ha, one_mul] using h
    simp only [axis953Sign, if_neg ha, nativeScalarOrientationSign, if_pos hr]

theorem gauge_absolute (a : ℝ) :
    |LinearMap.det (retained950NativeGauge a).toLinearEquiv.toLinearMap| = 1 := by
  rw [gauge_det]
  by_cases ha : a < 0 <;> simp [axis953Sign, ha]

#print axioms gauge_det
#print axioms gauge_symm_det
#print axioms gauge_density
#print axioms gauge_absolute

end Knot036.Chart
