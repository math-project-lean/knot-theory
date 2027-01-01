import DG10C993Downstream
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996PD06V2
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapIntrinsicCollar

theorem actual_original_cap_double (x:TargetSpectralPoint) (d:SourceWorkingDisk x)
 (n:ℕ) (hn:0<n) : PD06.PhysicalCapAndDouble x d n hn :=
 PD06.actual.{0}.capAndClosedDouble x d n hn

theorem actual_original_pair (x:TargetSpectralPoint) (d:SourceWorkingDisk x)
 (p:ℕ) (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) : DG10C993.OriginalFamilyOutput x d p :=
 DG10.actual.actualPairs x d p w hw h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996PD06V2
