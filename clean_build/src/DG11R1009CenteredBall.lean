import DG11R1009Joint
noncomputable section
set_option autoImplicit false
open Set Metric DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1009
open KnotHolonomy.Dots.SharedGeometry
open DG11R1005

def CenteredRelativeAction (H:E4→E4) (c:E4) (L:E4≃L[ℝ]E4) (r:ℝ) (hr:0<r) : Prop :=
 ∃F:C(ball (0:E4) r,E4),(∀w,F w=H (c+w)) ∧
 ∃hF:MapsTo F ({(⟨0,mem_ball_self hr⟩:ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ),
 integralRelativeHomologyMap 4 F hF =
 (SignType.sign (LinearMap.det L.toLinearMap):ℤ) •
 integralRelativeHomologyMap 4 (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr)

/-- Center only, preserving the preassigned radius and its actual homotopy. -/
theorem centered_same_ball_action (H:E4→E4) (c:E4) (L:E4≃L[ℝ]E4)
 (r:ℝ) (hr:0<r) (hc:ContinuousOn H (closedBall c r))
 (hnon:∀u∈closedBall c r,u≠c→∀t:ℝ,t∈Icc (0:ℝ) 1→
   L (u-c)+t • (H u-L (u-c))≠0) : CenteredRelativeAction H c L r hr := by
 have htrans:MapsTo (fun w:E4=>c+w) (ball (0:E4) r) (closedBall c r):=by
   intro w hw
   change dist (c+w) c≤r
   simpa only [dist_eq_norm,add_sub_cancel_left,sub_zero] using le_of_lt (mem_ball.mp hw)
 have hcont:ContinuousOn (fun w:E4=>H (c+w)) (ball (0:E4) r):=
   hc.comp (continuous_const.add continuous_id).continuousOn htrans
 let F:C(ball (0:E4) r,E4):=⟨fun w=>H (c+w),hcont.domRestrict⟩
 let z:ball (0:E4) r:=⟨0,mem_ball_self hr⟩
 have ha:∀w:ball (0:E4) r,w≠z→∀s:I,L w+(s:ℝ) • (F w-L w)≠0:=by
   intro w hw s
   have hw0:(w:E4)≠0:=fun h=>hw (Subtype.ext h)
   have hne:c+(w:E4)≠c:=by intro h; exact hw0 (add_left_cancel (h.trans (add_zero c).symm))
   convert hnon (c+w) (htrans w.property) hne s s.property using 1
   simp only [add_sub_cancel_left]
   rfl
 have hf:MapsTo F ({z}ᶜ) ({(0:E4)}ᶜ):=by
   intro w hw h
   have hh:=ha w (by simpa using hw) 1
   have hh':F w≠0:=by simpa using hh
   exact hh' h
 exact ⟨F,fun _=>rfl,hf,ball_map_sign_of_homotopy r hr L F hf ha⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1009
