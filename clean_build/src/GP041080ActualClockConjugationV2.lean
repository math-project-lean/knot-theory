import GP041078SamePPositiveClockV3
noncomputable section
set_option autoImplicit false
open KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041080
open GP041074
theorem original_clock_conjugation (n : ℕ) (z : ℂ) :
    nativeComplexCover n (star z) = star (nativeComplexCover n z) := by
  rw [original_radial_clock_formula,original_radial_clock_formula]
  simp
/-- Simultaneous source and target conjugation leaves the literal original clock unchanged. -/
theorem original_clock_two_sided_conjugation (n : ℕ) (z : ℂ) :
    star (nativeComplexCover n (star z)) = nativeComplexCover n z := by
  rw [original_clock_conjugation,star_star]
theorem actual_incoming_conjugate_readout (n : ℕ) (p : incomingCapBall) :
    star (incomingNormalCoordinate (incomingNativeBallMap n p).val) =
      nativeComplexCover n (star (incomingNormalCoordinate p.val)) := by
  change star (incomingNormalCoordinate (incomingNativeCover n p.val)) = _
  rw [incomingNativeCover_normal,original_clock_conjugation]
#print axioms original_clock_conjugation
#print axioms original_clock_two_sided_conjugation
#print axioms actual_incoming_conjugate_readout
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041080
