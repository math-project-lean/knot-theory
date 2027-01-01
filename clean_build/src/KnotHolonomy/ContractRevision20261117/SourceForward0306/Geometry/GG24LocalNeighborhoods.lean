import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24LocalFrameReadback
import Mathlib.Topology.Connected.LocallyPathConnected
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapCyclicCover
open GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def actualBoundaryCover_locallyPathConnected : LocallyPathConnectedSpace (ActualBoundaryCover x d n) := by
  letI : LocallyPathConnectedSpace (KnotHolonomy.Family.KnotComplement.Complement d.representative) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact (actualBoundaryCover_localHomeomorph x d n).locallyPathConnectedSpace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualBoundaryCover_localHomeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualBoundaryCover_locallyPathConnected
#check pathComponentIn_mem_nhds
#check locallyPathConnectedSpace_iff_isOpen_pathComponentIn
#print pathComponentIn
#print JoinedIn

#check ChartedSpace.locallyPathConnectedSpace
