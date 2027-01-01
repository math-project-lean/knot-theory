import BoundaryHmOrderDrop
import GeometryLocalizedOrderMap
import GeometryStageInstances

/-! The consecutive-order map is built on the literal original boundary
Hm spaces and original dense insertion. Its local version is the restriction
of that same map to the actual compact-stage closures. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryActualSobolev P033OriginalBoundaryNegativeDual NativeSobolevCompletion
open P038.LocalizedCompletion
namespace P038.BoundaryOrderDrop
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) (circle0 : Circle)

local notation "A" => BoundaryActualAtlas.atlas S hS side

local instance boundaryRestrictionCoreAddCommGroup : AddCommGroup (BoundaryActualCore.Core S hS side) :=
  P038.StageInstances.linearCoreAddGroup (BoundaryActualTransport.transport S hS side)
local instance boundaryRestrictionCoreModule : Module ℝ (BoundaryActualCore.Core S hS side) :=
  (BoundaryActualCore.Core S hS side).module
local instance boundaryCompactAddCommGroup (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) : AddCommGroup (boundaryCompactStage S hS side i Q) :=
  Submodule.addCommGroup _
local instance boundaryCompactModule (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) : Module ℝ (boundaryCompactStage S hS side i Q) :=
  (boundaryCompactStage S hS side i Q).module

def compactInsertion (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (m : ℕ) : boundaryCompactStage S hS side i Q →ₗ[ℝ] Hm S hS side circle0 m :=
  (hmInsertion S hS side circle0 m).comp (boundaryCompactStage S hS side i Q).subtype

abbrev CompactStage (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (m : ℕ) := closedStage (compactInsertion S hS side circle0 i Q m)

def compactOrderDrop (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (m : ℕ) : CompactStage S hS side circle0 i Q (m+1) →L[ℝ]
    CompactStage S hS side circle0 i Q m :=
  P038.LocalizedOrderMap.restrict (compactInsertion S hS side circle0 i Q m)
    (compactInsertion S hS side circle0 i Q (m+1)) (originalOrderDrop S hS side circle0 m)
    (fun s => originalOrderDrop_core S hS side circle0 m s.val)

theorem compactOrderDrop_core (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (m : ℕ) (s : boundaryCompactStage S hS side i Q) :
    compactOrderDrop S hS side circle0 i Q m
      (stageInsertion (compactInsertion S hS side circle0 i Q (m+1)) s) =
        stageInsertion (compactInsertion S hS side circle0 i Q m) s :=
  P038.LocalizedOrderMap.restrict_core _ _ _ _ s

theorem compactOrderDrop_norm (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (m : ℕ) (u : CompactStage S hS side circle0 i Q (m+1)) :
    ‖compactOrderDrop S hS side circle0 i Q m u‖ ≤ ‖u‖ :=
  originalOrderDrop_norm S hS side circle0 m u.val

#print axioms compactOrderDrop_core
#print axioms compactOrderDrop_norm
end P038.BoundaryOrderDrop
