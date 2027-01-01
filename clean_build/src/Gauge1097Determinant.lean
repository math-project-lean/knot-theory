import Original1096SameC0RawMeasure
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983

theorem gauge1097_det (a:ℝ):
 (retained950NativeGauge a).toLinearMap.det=axis953Sign a :=by
 calc
  (retained950NativeGauge a).toLinearMap.det=(axis953Frame a).toLinearMap.det:=
   LinearMap.det_conj (axis953Frame a).toLinearMap original891SourceFrame.toLinearEquiv
  _=axis953Sign a:=axis953_frame_det a

theorem gauge1097_symm_det (a:ℝ):
 (retained950NativeGauge a).symm.toLinearMap.det=axis953Sign a :=by
 calc
  (retained950NativeGauge a).symm.toLinearMap.det=(axis953Frame a).symm.toLinearMap.det:=
   LinearMap.det_conj (axis953Frame a).symm.toLinearMap original891SourceFrame.toLinearEquiv
  _=axis953Sign a:=axis953_frame_symm_det a

theorem gauge1097_abs_det (a:ℝ):
 |(retained950NativeGauge a).toLinearMap.det|=1 ∧
 |(retained950NativeGauge a).symm.toLinearMap.det|=1 :=by
 rw [gauge1097_det,gauge1097_symm_det]
 by_cases h:a<0 <;> simp [axis953Sign,h]
#print axioms gauge1097_det
#print axioms gauge1097_symm_det
#print axioms gauge1097_abs_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
