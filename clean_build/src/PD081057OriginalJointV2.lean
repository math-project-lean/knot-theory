import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD07
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open PD03Reentry1024

/-- One genuine original physical carrier, with the accepted actual cap orientation family
and the new actual public support-cap packet on its closed supports. -/
theorem original_physical_support_joint (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (K L : Set (GC01.ActualAuxiliaryDouble x d n hn))
    (hK : IsClosed K) (hL : IsClosed L) :
    PD06.PhysicalCapAndDouble x d n hn ∧
      UnionCapCertificate SC20.actual PD01Data.actual PD02Data.actual
        (TopCat.of (GC01.ActualAuxiliaryDouble x d n hn)) Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl :=
  ⟨PD06.actual.{0}.capAndClosedDouble x d n hn,
    PD07Data.actual.original_pair (TopCat.of (GC01.ActualAuxiliaryDouble x d n hn)) Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
