import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG04
import DG041025PhysicalJointV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
open _root_.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG06Reentry1025
open DG04Reentry1025
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GP02 Geometry.GP03 GC01
attribute [local instance] quotientTopology
/-- DG06-facing independence on the ACTUAL Sigma product: degree1 primitive,
5-chain boundary, and full-union support error. No Thom/fundamental class premise. -/
theorem original_sigma_both (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Geometry d.disk)
    (K L : Set (OriginalSigma x d G × OriginalSigma x d G))
    (hK : IsClosed K) (hL : IsClosed L) :
    BothRepresentatives SC20.actual PD01Data.actual PD02Data.actual
      (TopCat.of (OriginalSigma x d G × OriginalSigma x d G)) K L hK hL 2 2 :=
  (DG04Data.actual.normal_two (TopCat.of (OriginalSigma x d G × OriginalSigma x d G)) K L hK hL).representatives
/-- DG06-facing independence on the ACTUAL retained double product: degree3
primitive, 9-chain boundary, and full-union support error. -/
theorem original_double_both (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n)
    (K L : Set (ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn))
    (hK : IsClosed K) (hL : IsClosed L) :
    BothRepresentatives SC20.actual PD01Data.actual PD02Data.actual
      (TopCat.of (ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn)) K L hK hL 4 4 :=
  (DG04Data.actual.normal_four (TopCat.of (ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn)) K L hK hL).representatives
#print axioms original_sigma_both
#print axioms original_double_both
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG06Reentry1025
