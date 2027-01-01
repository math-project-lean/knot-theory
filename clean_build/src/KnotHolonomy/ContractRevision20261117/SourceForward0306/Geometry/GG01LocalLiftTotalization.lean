import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01PhysicalLocalBranch
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk) (n : ℕ)

/-- A total function retaining the constructed local branch near q0.
Outside that neighborhood only a genuine point of the actual fibre is chosen;
no global continuity or globally coherent seam is claimed. -/
def actualPhysicalLocalLift (q0 q : physicalEndOpen G true) : ActualBoundaryCover x d n := by
  classical
  exact if q∈actualPhysicalBranchDomain x d G n q0 then
    actualPhysicalBoundaryBranch x d G n q0 q
  else actualBoundaryLiftAt x d n (actualPhysicalEndProjection G true q)

theorem actualPhysicalLocalLift_projection (q0 q : physicalEndOpen G true) :
    actualBoundaryCoverProjection x d n (actualPhysicalLocalLift x d G n q0 q)=
      actualPhysicalEndProjection G true q := by
  unfold actualPhysicalLocalLift
  split_ifs with h
  · exact actualPhysicalBoundaryBranch_projection x d G n q0 q h
  · rfl

theorem actualPhysicalLocalLift_continuousAt (q0 : physicalEndOpen G true) :
    ContinuousAt (actualPhysicalLocalLift x d G n q0) q0 := by
  have hn := (actualPhysicalBranchDomain_open x d G n q0).mem_nhds
    (actualPhysicalBranchDomain_center x d G n q0)
  have he : actualPhysicalLocalLift x d G n q0 =ᶠ[𝓝 q0]
      actualPhysicalBoundaryBranch x d G n q0 := by
    filter_upwards [hn] with q hq
    simp only [actualPhysicalLocalLift,if_pos hq]
  have hc := (actualPhysicalBoundaryBranch_continuousOn x d G n q0).continuousAt hn
  exact hc.congr_of_eventuallyEq he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualPhysicalLocalLift_projection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualPhysicalLocalLift_continuousAt
