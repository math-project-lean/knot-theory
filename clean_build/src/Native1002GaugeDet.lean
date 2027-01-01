import Outgoing1002JointGate
noncomputable section
set_option autoImplicit false
open Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
open GG02.Reentry983
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem native950_gauge_det (a:ℝ):
 (retained950NativeGauge a).toLinearMap.det=axis953Sign a :=by
 have h:=LinearMap.det_conj (axis953Frame a).toLinearMap original891SourceFrame.toLinearEquiv
 exact h.trans (axis953_frame_det a)

theorem native950_gauge_symm_det (a:ℝ):
 (retained950NativeGauge a).symm.toLinearMap.det=axis953Sign a :=by
 have h:=LinearMap.det_conj (axis953Frame a).symm.toLinearMap original891SourceFrame.toLinearEquiv
 exact h.trans (axis953_frame_symm_det a)

/-- Normalization uses the actual Model4 gauges, rather than identifying Model4 with Coord4. -/
theorem native950_gauged_det (a b:ℝ) (P:Model 4→Model 4) (z:Model 4)
 (hp:DifferentiableAt ℝ P z):
 (fderiv ℝ (fun v=>retained950NativeGauge b (P ((retained950NativeGauge a).symm v)))
  (retained950NativeGauge a z)).det=axis953Sign b*(fderiv ℝ P z).det*axis953Sign a :=by
 let e:=retained950NativeGauge a
 let f:=retained950NativeGauge b
 have hp0:HasFDerivAt P (fderiv ℝ P z) (e.symm (e z)):=by
  rw [e.symm_apply_apply];exact hp.hasFDerivAt
 have h:=f.hasFDerivAt.comp (e z) (hp0.comp (e z) e.symm.hasFDerivAt)
 change (fderiv ℝ (f ∘ P ∘ e.symm) (e z)).det=_
 rw [h.fderiv]
 change LinearMap.det (f.toLinearMap.comp ((fderiv ℝ P z).toLinearMap.comp e.symm.toLinearMap))=_
 rw [LinearMap.det_comp,LinearMap.det_comp,native950_gauge_det,native950_gauge_symm_det,mul_assoc]

theorem native950_gauged_positive (a b:ℝ) (P:Model 4→Model 4) (z:Model 4)
 (hp:DifferentiableAt ℝ P z) {ws wt:ℝ}
 (hs:0<axis953Sign a*ws) (ht:0<axis953Sign b*wt)
 (hc:0<wt*(fderiv ℝ P z).det/ws):
 0<(fderiv ℝ (fun v=>retained950NativeGauge b (P ((retained950NativeGauge a).symm v)))
  (retained950NativeGauge a z)).det :=by
 rw [native950_gauged_det a b P z hp]
 exact axis953_raw_scalar hs ht hc
#print axioms native950_gauge_det
#print axioms native950_gauged_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
