import BoundarySobolevMatrixBase

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000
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




def chartCore (i : (A).Chart) (Q : Set (A).Model)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (m : ℕ) : boundaryCompactStage S hS side i Q →ₗ[ℝ] SchwartzGraphCompletion 3 12 m :=
  (P038.ChartMatrixTransport.multiplier c (matrix S hS side i) (matrix_smooth S hS side i) m).toLinearMap.comp
    (rawGraph S hS side i Q hQ hQU m)

theorem chartCore_inverse (i : (A).Chart) (Q : Set (A).Model)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (c : NativeCutoff A i Q) (m : ℕ) (s : boundaryCompactStage S hS side i Q) :
    P038.ChartMatrixTransport.multiplier c (inverseMatrix S hS side i) (inverseMatrix_smooth S hS side i) m
      (chartCore S hS side i Q hQ hQU c m s) = rawGraph S hS side i Q hQ hQU m s :=
  P038.ChartMatrixTransport.multiplier_core_inverse c (matrix S hS side i) (inverseMatrix S hS side i)
    (matrix_smooth S hS side i) (inverseMatrix_smooth S hS side i) m
    (rawSchwartz S hS side i Q hQ hQU s)
    (P038.PacketChartCore.field_zero_outside (BoundaryActualTransport.transport S hS side) i Q readout s)
    (fun x hx => matrix_inverse S hS side i x (hQU hx) _)


end P038.BoundarySobolev
