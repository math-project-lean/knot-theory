import BoundaryStageInstances
import GeometryReconstructionBoundTransfer
import BoundaryReconstructionGraph
import BoundaryReconstructionSupport
import BoundarySobolevRaw

/-! Literal compact packets are equivalent to the actual original boundary
compact stage. This supplies reconstruction on the same core, with its
original global support law, instead of introducing a replacement carrier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function
open scoped Topology ContDiff BigOperators
namespace P038.BoundaryReconstruction
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactTestStages P033OriginalBoundaryNegativeDual
open P038.BoundaryCompactSynthesis P038.BoundaryPhysicalFrames P038.Cutoffs
open P038BoundaryDeckFixed P038BoundaryDeckEquivariant P038.BoundaryDeckSmooth
open NativeEuclideanL2
open P038.BoundaryCoordinates
open P038.BoundaryStageProjections
open NativeCompactMultipliers NativeWeakJetFaithfulness
local notation "E" => BoundaryI01Atlas.E3
local notation "F" => BoundaryActualTransport.Fiber
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side


variable {i : ((BoundaryActualAtlas.atlas S hS side)).Chart} {Q : Set E} (c : NativeCutoff (BoundaryActualAtlas.atlas S hS side) i Q)



variable (circle0 : Circle) (m : ℕ)
local instance : AddCommGroup (boundaryCompactStage S hS side i c.carrier) :=
  P038.BoundaryStageInstances.compactAddGroup S hS side i c.carrier
local instance : Module ℝ (boundaryCompactStage S hS side i c.carrier) :=
  P038.BoundaryStageInstances.compactModule S hS side i c.carrier

local notation "J" => P038.BoundarySobolev.insertion S hS side i c.carrier circle0 m

def stageCore : SchwartzGraphCore 3 12 m →ₗ[ℝ] P038.LocalizedCompletion.closedStage J :=
  (P038.LocalizedCompletion.stageInsertion J).comp
    (show SchwartzGraphCore 3 12 m →ₗ[ℝ] boundaryCompactStage S hS side i c.carrier from core S hS side c)

/-- Boundedness is proved from actual original Hm norm comparison and the
finite native deck pullbacks. The outer cutoff is constructed by E16. -/
theorem stageCore_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzGraphCore 3 12 m,
    ‖stageCore S hS side c circle0 m f‖ ≤ C * ‖(f : SchwartzGraphCompletion 3 12 m)‖ := by
  let δ := nativeCutoff A i c.carrier c.compact_carrier c.carrier_subset
  let Rcore : SchwartzGraphCore 3 12 m →ₗ[ℝ] boundaryCompactStage S hS side i c.carrier :=
    core S hS side c
  let Sgraph : SchwartzGraphCore 3 12 m →ₗ[ℝ] SchwartzGraphCompletion 3 12 m :=
    (coordinateOperator S hS side c m).toLinearMap.comp
      (P038.OriginalReconstructionExtension.insert (d := 3) (r := 12) (m := m))
  exact P038.ReconstructionBoundTransfer.bound J
    (rawGraph S hS side i c.carrier c.compact_carrier c.carrier_subset m) Rcore Sgraph
    (P038.BoundarySobolev.raw_core_two_sided S hS side i c.carrier
      c.compact_carrier c.carrier_subset δ circle0 m)
    ⟨‖coordinateOperator S hS side c m‖,norm_nonneg _,
      fun f => (coordinateOperator S hS side c m).le_opNorm (f : SchwartzGraphCompletion 3 12 m)⟩
    (fun f => (coordinateOperator_core S hS side c m f).symm)

def completeStage : SchwartzGraphCompletion 3 12 m →L[ℝ] P038.LocalizedCompletion.closedStage J :=
  P038.OriginalReconstructionExtension.complete (stageCore S hS side c circle0 m)

theorem completeStage_core (f : SchwartzGraphCore 3 12 m) :
    completeStage S hS side c circle0 m (f : SchwartzGraphCompletion 3 12 m) =
      stageCore S hS side c circle0 m f := by
  obtain ⟨C,hC,hbound⟩ := stageCore_bound S hS side c circle0 m
  exact P038.OriginalReconstructionExtension.complete_core _ C hbound f

/-- Actual arbitrary-test reconstruction into the SAME original physical Hm. -/
def complete : SchwartzGraphCompletion 3 12 m →L[ℝ] BoundaryActualSobolev.Hm S hS side circle0 m :=
  (P038.LocalizedCompletion.closedStage J).subtypeL.comp (completeStage S hS side c circle0 m)

theorem complete_core (f : SchwartzGraphCore 3 12 m) :
    complete S hS side c circle0 m (f : SchwartzGraphCompletion 3 12 m) =
      BoundaryActualSobolev.hmInsertion S hS side circle0 m
        (core S hS side c (schwartzReadout 3 12 m f)).val := by
  change (completeStage S hS side c circle0 m (f : SchwartzGraphCompletion 3 12 m)).val = _
  rw [completeStage_core]
  rfl

end P038.BoundaryReconstruction
