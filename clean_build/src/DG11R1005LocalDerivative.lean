import DG11R1005BallHomotopy
noncomputable section
set_option autoImplicit false
open Set Metric DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
open KnotHolonomy.Dots.SharedGeometry
/-- An honest local continuous map with invertible derivative has relative
local action sign(det L), via the original homology and the proved 996 homotopy.
The inclusion remains explicit; no global Thom or excision sum is asserted. -/
theorem local_derivative_relative_sign
 (H:E4→E4) (U:Set E4) (hu:IsOpen U) (h0:(0:E4)∈U)
 (hc:ContinuousOn H U) (L:E4≃L[ℝ]E4) (hz:H 0=0)
 (hd:HasFDerivAt H (L:E4→L[ℝ]E4) 0) :
 ∃r:ℝ,∃hr:0<r,ball (0:E4) r⊆U ∧
 ∃F:C(ball (0:E4) r,E4),(∀w,F w=H w) ∧
 ∃hF:MapsTo F ({(⟨0,mem_ball_self hr⟩:ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ),
 integralRelativeHomologyMap 4 F hF =
 (SignType.sign (LinearMap.det L.toLinearMap):ℤ) •
 integralRelativeHomologyMap 4 (singularSubspaceInclusion (ball (0:E4) r)) (ball_inclusion_avoids r hr) := by
 obtain ⟨r,hr,hsub,hnon⟩:=DG11R996.regular_zero_same_window_homotopy H 0 U hu h0 L hz hd
 let F:C(ball (0:E4) r,E4):=⟨fun w=>H w,(hc.mono hsub).domRestrict⟩
 let z:ball (0:E4) r:=⟨0,mem_ball_self hr⟩
 have ha:∀w:ball (0:E4) r,w≠z→∀s:I,L w+(s:ℝ) • (F w-L w)≠0:=by
   intro w hw s
   have hw0:(w:E4)≠0:=fun h=>hw (Subtype.ext h)
   convert hnon w w.property hw0 s s.property using 1
   simp only [sub_zero]
   rfl
 have hf:MapsTo F ({z}ᶜ) ({(0:E4)}ᶜ):=by
   intro w hw h
   have hh:=ha w (by simpa using hw) 1
   have hh':F w≠0:=by simpa using hh
   exact hh' h
 refine ⟨r,hr,hsub,F,fun _=>rfl,hf,?_⟩
 exact ball_map_sign_of_homotopy r hr L F hf ha
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
