import Outgoing914ActualProjectionSignV4
import Actual905PostedProjectionRatioV4
import Pullback910ChainV3
import Incoming909PhysicalFrame
noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
theorem outgoing922_actual_joint_gate (A : E4→L[ℝ]E4) :
 physicalFourVolume (fun i=>A (incoming909PhysicalBasis i))=A.toLinearMap.det := incoming909_frame_jacobian A
#print axioms outgoing922_actual_joint_gate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
