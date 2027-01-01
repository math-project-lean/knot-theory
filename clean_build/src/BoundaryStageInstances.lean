import GeometryStageInstances
import BoundaryStageProjections

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open Set
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P033OriginalBoundaryNegativeDual
namespace P038.BoundaryStageInstances
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)

@[instance_reducible] def coreAddGroup : AddCommGroup (BoundaryActualCore.Core S hS side) :=
  P038.StageInstances.linearCoreAddGroup (BoundaryActualTransport.transport S hS side)

@[instance_reducible] def compactAddGroup (i : (BoundaryActualAtlas.atlas S hS side).Chart)
    (Q : Set BoundaryI01Atlas.E3) : AddCommGroup (boundaryCompactStage S hS side i Q) := by
  letI : AddCommGroup (BoundaryActualCore.Core S hS side) := coreAddGroup S hS side
  exact Submodule.addCommGroup _

@[instance_reducible] def compactModule (i : (BoundaryActualAtlas.atlas S hS side).Chart)
    (Q : Set BoundaryI01Atlas.E3) : Module ℝ (boundaryCompactStage S hS side i Q) := inferInstance

end P038.BoundaryStageInstances
