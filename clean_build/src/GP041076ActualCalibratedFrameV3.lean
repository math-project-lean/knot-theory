import GP041076OriginalComplexFrameV3
import GP041076ActualFrameDetV4
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041076

def originalIncomingClockFrame : Fin 4 → KnotHolonomy.Dots.SharedGeometry.E4 :=
  ![EuclideanSpace.single 0 1,EuclideanSpace.single 1 1,incomingNormalEmbedding 1,incomingNormalEmbedding Complex.I]

theorem originalIncomingClockFrame_eq : originalIncomingClockFrame = fourFrame unknotRepresentative 1 := by
  funext i
  fin_cases i <;> simp [originalIncomingClockFrame,fourFrame,unknot_position_one,
    unknot_unitTangent_one,incomingNormalEmbedding_one,incomingNormalEmbedding_I]

theorem actual_incoming_clock_frame_calibrated_positive :
    0 < physicalCalibratedVolume false originalIncomingClockFrame := by
  have hv : 0 < physicalFourVolume originalIncomingClockFrame := by
    rw [originalIncomingClockFrame_eq,physicalFourVolume_apply]
    exact actual_unknot_ordered_frame_det_pos
  simpa [physicalCalibratedVolume] using hv
#print axioms originalIncomingClockFrame_eq
#print axioms actual_incoming_clock_frame_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041076
