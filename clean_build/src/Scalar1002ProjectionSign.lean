import Outgoing1002JointGate
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
/-- Both original projection calibrations have the same negative sign. -/
theorem scalar950_projection_sign {ws wt ds dt d:ℝ}
 (hs:ws*ds<0) (ht:wt*dt<0) (chain:ds=dt*d):0<wt*d/ws :=by
 have hws:ws≠0:=by intro h;rw [h,zero_mul] at hs;exact lt_irrefl _ hs
 have hdt:dt≠0:=by intro h;rw [h,mul_zero] at ht;exact lt_irrefl _ ht
 have hd:d≠0:=by intro h;rw [h,mul_zero] at chain;rw [chain,mul_zero] at hs;exact lt_irrefl _ hs
 have pos:0<((-wt*dt)/(-ws*ds))*d^2:=
  mul_pos (div_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero hd)
 have eq:((-wt*dt)/(-ws*ds))*d^2=wt*d/ws:=by
  rw [chain]
  field_simp
 rwa [eq] at pos
#print axioms scalar950_projection_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
