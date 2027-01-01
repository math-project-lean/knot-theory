import GP041074AllRadiusClockV2
noncomputable section
set_option autoImplicit false
open KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041074
theorem every_actual_incoming_regular_point_clock (n : ℕ) (p : incomingCapBall)
    (hp : p ∉ incomingCapDivisor) :
    ∃ r : ℝ, 0<r ∧ ∃ z : ℂ, ‖z‖=1 ∧
      incomingNormalCoordinate p.val = r • z ∧
      incomingNormalCoordinate ((incomingNativeBallMap n p).val) = r • z^n := by
  have hv : incomingNormalCoordinate p.val ≠ 0 := by
    intro h
    apply hp
    exact (incomingNormalCoordinate_zero_iff p.val).mp h
  let r : ℝ := ‖incomingNormalCoordinate p.val‖
  have hr : 0<r := norm_pos_iff.mpr hv
  let z : ℂ := r⁻¹ • incomingNormalCoordinate p.val
  have hz : ‖z‖=1 := by simp [z,r,hv]
  have he : incomingNormalCoordinate p.val = r • z := by
    simp [z,ne_of_gt hr]
  exact ⟨r,hr,z,hz,he,actual_incoming_ball_normal_clock n p r hr z hz he⟩
#print axioms every_actual_incoming_regular_point_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041074
