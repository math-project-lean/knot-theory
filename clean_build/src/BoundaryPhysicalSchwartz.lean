import BoundaryStageInstances
import BoundarySobolevMatrixCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 60000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeEuclideanL2 NativeFiniteJets NativeCompactTestStages NativeSobolevCompletion
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open P033OriginalBoundaryNegativeDual BoundaryActualSobolev
open P038.BoundaryStageProjections P038.BoundaryCoordinates P038.BoundaryPhysicalFrames P038.Cutoffs
namespace P038.BoundarySobolev
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side




/-- A single actual physical Schwartz field works at every finite order. -/
def chartSchwartz (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (s : boundaryCompactStage S hS side i Q) : SchwartzMap (NativeE 3) (NativeE 12) :=
  P038.NegativeMatrixMultiplier.smoothProduct
    (P038.ChartMatrixTransport.matrix c (P038.BoundarySobolev.matrix S hS side i))
    (P038.ChartMatrixTransport.matrix_smooth c _ (P038.BoundarySobolev.matrix_smooth S hS side i))
    c.carrier c.compact_carrier (P038.ChartMatrixTransport.matrix_support c _)
    (rawSchwartz S hS side i Q hQ hQU s)

theorem chartCore_sameSchwartz (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (m : ℕ) (s : boundaryCompactStage S hS side i Q) :
    chartCore S hS side i Q hQ hQU c m s =
      ((show SchwartzGraphCore 3 12 m from chartSchwartz S hS side i Q hQ hQU c s) :
        SchwartzGraphCompletion 3 12 m) :=
  P038.NegativeMatrixMultiplier.completedCompactMatrix_smoothCore
    (P038.ChartMatrixTransport.matrix c (P038.BoundarySobolev.matrix S hS side i))
    (P038.ChartMatrixTransport.matrix_smooth c _ (P038.BoundarySobolev.matrix_smooth S hS side i))
    c.carrier c.compact_carrier (P038.ChartMatrixTransport.matrix_support c _)
    (rawSchwartz S hS side i Q hQ hQU s)

theorem chartSchwartz_support (i : (BoundaryActualAtlas.atlas S hS side).Chart) (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (s : boundaryCompactStage S hS side i Q) :
    tsupport (chartSchwartz S hS side i Q hQ hQU c s) ⊆ Q := by
  apply closure_minimal _ hQ.isClosed
  intro x hx
  by_contra hn
  apply hx
  change (P038.ChartMatrixTransport.matrix c (P038.BoundarySobolev.matrix S hS side i) x)
    (rawSchwartz S hS side i Q hQ hQU s x) = 0
  have hz : rawSchwartz S hS side i Q hQ hQU s x = 0 :=
    P038.PacketChartCore.field_zero_outside (BoundaryActualTransport.transport S hS side) i Q readout s x hn
  rw [hz,map_zero]


@[simp] theorem chartSchwartz_apply (i : (BoundaryActualAtlas.atlas S hS side).Chart)
    (Q : Set BoundaryI01Atlas.E3) (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i)
    (c : NativeCutoff A i Q) (s : boundaryCompactStage S hS side i Q) (x : BoundaryI01Atlas.E3) :
    chartSchwartz S hS side i Q hQ hQU c s x =
      P038.BoundaryPhysicalFrames.physical S hS side i x (s.val.val i x) := by
  change c.value x • physical S hS side i x (readout.symm (readout (s.val.val i x))) = _
  rw [readout.symm_apply_apply]
  by_cases hx : x ∈ Q
  · rw [c.one x (c.contains hx),one_smul]
  · rw [s.property.1 x hx,map_zero,smul_zero]

#print axioms chartCore_sameSchwartz
#print axioms chartSchwartz_apply
end P038.BoundarySobolev
