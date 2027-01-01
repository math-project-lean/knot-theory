import Outgoing922Gate
noncomputable section
set_option autoImplicit false
open Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

theorem outgoing922_factor (P:Coord 4→Coord 4) (y:Coord 4) (W:E4→E4)
 (hp:DifferentiableAt ℝ P y) (hw:DifferentiableAt ℝ W (original891TargetFrame (P y))) :
 (fderiv ℝ (fun v=>W (original891TargetFrame (P (original891TargetFrame.symm v)))) (original891TargetFrame y)).det =
 (fderiv ℝ W (original891TargetFrame (P y))).det*(fderiv ℝ P y).det := by
 let e:=original891TargetFrame
 let G:=fun v=>e (P (e.symm v))
 have hp0 : HasFDerivAt P (fderiv ℝ P y) (e.symm (e y)) := by rw [e.symm_apply_apply]; exact hp.hasFDerivAt
 have hg : HasFDerivAt G (e.toContinuousLinearMap.comp ((fderiv ℝ P y).comp e.symm.toContinuousLinearMap)) (e y) :=
   e.hasFDerivAt.comp (e y) (hp0.comp (e y) e.symm.hasFDerivAt)
 have hw0 : HasFDerivAt W (fderiv ℝ W (e (P y))) (G (e y)) := by simpa [G] using hw.hasFDerivAt
 have hf:=hw0.comp (e y) hg
 change (fderiv ℝ (W ∘ G) (e y)).det=_
 rw [hf.fderiv]
 have h:=LinearMap.det_conj (fderiv ℝ P y).toLinearMap e.toLinearEquiv
 exact (LinearMap.det_comp _ _).trans (congrArg (fun r:ℝ=>(fderiv ℝ W (e (P y))).det*r) h)

theorem outgoing922_positive_quotient {wt dw dp ws c N:ℝ} (hc:0<c) (hn:0<N)
 (hs:ws≠0) (ht:wt*dw<0) (he:-(dw*dp)=c*(N*ws)) : 0<wt*dp/ws :=by
 have hd:dw≠0:=by intro h;rw [h,mul_zero] at ht;exact (lt_irrefl _ ht)
 have hp:0<(-wt*dw)/(dw^2):=div_pos (by linarith) (sq_pos_of_ne_zero hd)
 have hr:-(dw*dp)/ws=c*N:=by rw [he];field_simp
 have hp2:0< -(dw*dp)/ws:=hr.symm ▸ mul_pos hc hn
 calc 0<((-wt*dw)/(dw^2))*(-(dw*dp)/ws):=mul_pos hp hp2
      _=wt*dp/ws:=by field_simp
#print axioms outgoing922_factor
#print axioms outgoing922_positive_quotient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
