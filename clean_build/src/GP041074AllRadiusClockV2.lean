import GP041074UnitClock
noncomputable section
set_option autoImplicit false
open KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041074
theorem original_radial_clock_formula (n : ℕ) (z : ℂ) :
    nativeComplexCover n z = ‖z‖ • ((‖z‖⁻¹ : ℝ) • z)^n := by
  simp [nativeComplexCover,coverMap,radialUnit,normalComplexCLM]
theorem original_positive_radius_clock (n : ℕ) (r : ℝ) (hr : 0<r)
    (z : ℂ) (hz : ‖z‖=1) : nativeComplexCover n (r • z) = r • z^n := by
  rw [original_radial_clock_formula]
  simp [Real.norm_eq_abs,abs_of_pos hr,hz,ne_of_gt hr]
theorem actual_incoming_ball_normal_clock (n : ℕ) (p : incomingCapBall)
    (r : ℝ) (hr : 0<r) (z : ℂ) (hz : ‖z‖=1)
    (hp : incomingNormalCoordinate p.val = r • z) :
    incomingNormalCoordinate ((incomingNativeBallMap n p).val) = r • z^n := by
  change incomingNormalCoordinate (incomingNativeCover n p.val) = _
  rw [incomingNativeCover_normal,hp]
  exact original_positive_radius_clock n r hr z hz
#print axioms original_radial_clock_formula
#print axioms original_positive_radius_clock
#print axioms actual_incoming_ball_normal_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041074
