import KnotHolonomy.ContractRevision20261109.SourceActualCapSlitContraction
import KnotHolonomy.ContractRevision20261109.SourceActualCapComplementLocalTopology

/-! The literal radial slit is a contractible open subspace of the SAME
original cap complement, including its actual sphere boundary points. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSlitTopology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapSlitContraction
open SourceActualCapComplementLocalTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem sourceCapSlitInclusion_isOpenEmbedding : IsOpenEmbedding (sourceCapSlitInclusion x d) := by
  refine ⟨?_,sourceCapSlitInclusion_range_open x d⟩
  apply IsEmbedding.of_comp (sourceCapSlitInclusion x d).continuous
    (show Continuous (fun z : SourceCapComplement x d => (z.val : E4)) from
      continuous_subtype_val.comp continuous_subtype_val)
  exact (IsEmbedding.subtypeVal : IsEmbedding (fun z : SourceCapSlit x d => z.val))

theorem sourceCapSlit_contractible : ContractibleSpace (SourceCapSlit x d) :=
  (sourceCapSlitHomotopyEquivPoint.{0} x d).contractibleSpace

theorem sourceCapSlit_simplyConnected : SimplyConnectedSpace (SourceCapSlit x d) := by
  letI := sourceCapSlit_contractible x d
  infer_instance

theorem sourceCapSlit_locallyPathConnected : LocallyPathConnectedSpace (SourceCapSlit x d) := by
  letI := sourceCapComplement_locallyPathConnected x d
  exact (sourceCapSlitInclusion_isOpenEmbedding x d).locallyPathConnectedSpace

#print axioms sourceCapSlitInclusion_isOpenEmbedding
#print axioms sourceCapSlit_contractible
#print axioms sourceCapSlit_locallyPathConnected
end KnotHolonomy.ContractRevision20261109.SourceActualCapSlitTopology
