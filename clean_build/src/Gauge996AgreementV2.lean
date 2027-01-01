import Incoming996JointGate
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry996
open GG02.Reentry983
/-- A real normalized chart's sign positivity fixes precisely the same original reflection as the point's genuine density. -/
theorem gauge996_frame_agreement (a w:ℝ) (h:0<axis953Sign a*w):axis953Frame a=axis953Frame w :=by
 by_cases ha:a<0
 · by_cases hw:w<0
   · simp only [axis953Frame,ite_eq_left ha,ite_eq_left hw]
   · have p:0< -w:=by simpa only [axis953Sign,ite_eq_left ha,neg_one_mul] using h
     exact False.elim (by linarith)
 · by_cases hw:w<0
   · have p:0<w:=by simpa only [axis953Sign,ite_eq_right ha,one_mul] using h
     exact False.elim (by linarith)
   · simp only [axis953Frame,ite_eq_right ha,ite_eq_right hw]

theorem gauge996_native_agreement (a w:ℝ) (h:0<axis953Sign a*w):
 retained950NativeGauge a=retained950NativeGauge w :=by
 unfold retained950NativeGauge
 rw [gauge996_frame_agreement a w h]
#print axioms gauge996_frame_agreement
#print axioms gauge996_native_agreement
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry996
