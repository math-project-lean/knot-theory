import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapComplementConnected SourceActualCapComplementLocalTopology
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapPuncturedDensity
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem originalCapCyclicCover_pathConnected : PathConnectedSpace (CapCyclicComplementCover x d n) := by
  letI := sourceCapComplement_pathConnected x d
  letI := sourceCapComplement_locallyPathConnected x d
  letI := capComplement_semilocallySimplyConnected x d
  infer_instance

theorem originalFullCap_preconnected : PreconnectedSpace (CapFilledCarrier x d n) := by
  letI := originalCapCyclicCover_pathConnected x d n
  have hd : DenseRange (capCoverInclusion x d n) := capCoverInclusion_dense x d n
  exact hd.preconnectedSpace (capCoverInclusion_continuous x d n)
#print axioms originalCapCyclicCover_pathConnected
#print axioms originalFullCap_preconnected
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
