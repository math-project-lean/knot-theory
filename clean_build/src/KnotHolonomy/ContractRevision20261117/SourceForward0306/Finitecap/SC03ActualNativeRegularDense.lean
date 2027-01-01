import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03DenseNativeDeckSign
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDenseSignExtension
noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn

/-- The retained branched cover's off-axis locus is dense in the exact
SC02 smooth native interior, including at all signed-integration charts. -/
theorem actualNativeRegular_dense :
    Dense {p : M | p.val ∈ range (capCoverInclusion x d n)} := by
  exact GC01.actualOriginalCover_dense_in_open x d n _
    (capInteriorOpen x d n hn).isOpen

#print axioms actualNativeRegular_dense
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
