import DG11R1017PositiveFamily
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02
noncomputable section
open KnotHolonomy.ContractRevision20261117.SourceForward0306
#check DG02.buildDG02
#print axioms DG02.buildDG02
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1021
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapIntrinsicCollar
theorem actual_pair_gate (x:TargetSpectralPoint) (d:SourceWorkingDisk x)
 (p:ℕ) (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d):DG10C993.OriginalFamilyOutput x d p:=
 DG10.actual.actualPairs x d p w hw h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1021
