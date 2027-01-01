import DG041025Joint
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
open _root_.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
open DG04Reentry1024
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GP02 Geometry.GP03 GC01
attribute [local instance] quotientTopology
/-- Actual original surface product, not the single filled four-cap. -/
theorem actual_sigma_two (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Geometry d.disk)
    (K L : Set (OriginalSigma x d G × OriginalSigma x d G))
    (hK : IsClosed K) (hL : IsClosed L) :
    SupportPacket (TopCat.of (OriginalSigma x d G × OriginalSigma x d G)) K L hK hL 1 2 :=
  actual_support_packet (TopCat.of (OriginalSigma x d G × OriginalSigma x d G)) K L hK hL 1 2
/-- Actual original auxiliary-double product used by the retained normal4 route. -/
theorem actual_double_four (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n)
    (K L : Set (ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn))
    (hK : IsClosed K) (hL : IsClosed L) :
    SupportPacket (TopCat.of (ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn)) K L hK hL 3 4 :=
  actual_support_packet (TopCat.of (ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn)) K L hK hL 3 4
#print axioms actual_sigma_two
#print axioms actual_double_four
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
