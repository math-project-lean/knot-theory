import DG11R1013ActualSigma
import DG11R1013ActualCapTarget
noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
open PD05
theorem original_target_action (s:ℝ) (h:s^2=1) :
 DifferentialGeometry.Topology.integralRelativeHomologyMap 4
 (actualPointOrientationCorrectionIso s h:C(RawDoubleCoords,RawDoubleCoords))
 (DG11R1013.signedTarget_puncture s h)=(SignType.sign s:ℤ) • LinearMap.id:=
 DG11R1013.signedTarget_relative_action s h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1017
