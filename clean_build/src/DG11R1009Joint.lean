import DG11R1005LocalDerivative
import DG11R1005ActualLinear
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1009
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
theorem original_pair_gate (x:TargetSpectralPoint) (d:SourceWorkingDisk x)
 (p:ℕ) (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d):DG10C993.OriginalFamilyOutput x d p:=
 DG10.actual.actualPairs x d p w hw h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1009
