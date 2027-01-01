import Incoming809Deck
noncomputable section
set_option autoImplicit false
open Function Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingMetricDeck001 SourceActualIncomingBallNative001 SourceActualIncomingNativeDeckIsotropy001

theorem actual958_rotation_apply (c:Circle) (v:E4):incomingMetricRotationIsometry c v=incomingNormalRotation c v:=rfl

theorem actual958_zero_apply (n:ℕ) (v:E4):actual958Ambient n 0 v=v:=by
 change incomingNormalRotation (actual958Phase n 0) v=v
 rw [actual958_phase_zero,actualIncomingNormalRotation_one]

theorem actual958_add_apply (n:ℕ) (hn:0<n) (a b:ZMod n) (v:E4):
 actual958Ambient n (a+b) v=actual958Ambient n a (actual958Ambient n b v):=by
 change incomingNormalRotation (actual958Phase n (a+b)) v=
   incomingNormalRotation (actual958Phase n a) (incomingNormalRotation (actual958Phase n b) v)
 rw [actual958_phase_add n hn,actualIncomingNormalRotation_mul]

/-- The original ambient action extends from the circle, whose every element is a square:
   its invertible determinant is therefore genuinely positive, including for even branch order. -/
theorem actual958_circle_det_pos (c:Circle):
 0<(incomingMetricRotationIsometry c).toContinuousLinearEquiv.toLinearMap.det:=by
 obtain ⟨θ,rfl⟩:=Circle.exp_surjective c
 let u:=Circle.exp (θ/2)
 let R: E4 ≃L[ℝ] E4 := (incomingMetricRotationIsometry u).toContinuousLinearEquiv
 have hue:u*u=Circle.exp θ:=by dsimp [u]; rw [←Circle.exp_add];congr 1; ring
 have h:(incomingMetricRotationIsometry (Circle.exp θ)).toContinuousLinearEquiv.toLinearMap=R.toLinearMap.comp R.toLinearMap:=by
   ext v i
   change incomingNormalRotation (Circle.exp θ) v i=incomingNormalRotation u (incomingNormalRotation u v) i
   rw [←hue,actualIncomingNormalRotation_mul]
 rw [h,LinearMap.det_comp]
 have hi:R.toLinearMap.comp R.symm.toLinearMap=(LinearMap.id:E4→ₗ[ℝ]E4):=by
   ext v i; change R (R.symm v) i=v i;rw [R.apply_symm_apply]
 have hp:R.toLinearMap.det * R.symm.toLinearMap.det=1:=by rw [←LinearMap.det_comp,hi,LinearMap.det_id]
 have hn:R.toLinearMap.det≠0:=fun h0=>by rw [h0,zero_mul] at hp;exact zero_ne_one hp
 nlinarith only [sq_pos_of_ne_zero hn]

theorem actual958_deck_det_pos (n:ℕ) (a:ZMod n):0<(actual958AmbientCLE n a).toLinearMap.det:=
 actual958_circle_det_pos _
#print axioms actual958_deck_det_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming809
