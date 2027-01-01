import BoundaryStageInstances
import BoundarySobolevRaw
import BoundarySobolevMatrixCore
import GeometryChartBoundsTransfer

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteJets NativeCompactTestStages NativeSobolevCompletion
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open P033OriginalBoundaryNegativeDual BoundaryActualSobolev
open P038.BoundaryStageProjections P038.BoundaryOrdinaryIntegral P038.Cutoffs
namespace P038.BoundarySobolev
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
variable (i : ((BoundaryActualAtlas.atlas S hS side)).Chart) (Q : Set ((BoundaryActualAtlas.atlas S hS side)).Model)
local instance : AddCommGroup (boundaryCompactStage S hS side i Q) :=
  P038.BoundaryStageInstances.compactAddGroup S hS side i Q
local instance : Module ℝ (boundaryCompactStage S hS side i Q) :=
  P038.BoundaryStageInstances.compactModule S hS side i Q



variable (hQ : IsCompact Q) (hQU : Q ⊆ ((BoundaryActualAtlas.atlas S hS side)).domain i)
  (c : NativeCutoff (BoundaryActualAtlas.atlas S hS side) i Q) (circle0 : Circle) (m : ℕ)

/-- E12 forward and inverse multipliers transfer proved original Hm bounds. -/
theorem physical_core_two_sided :
    ∃ F G : ℝ, 0 ≤ F ∧ 0 ≤ G ∧ ∀ s : boundaryCompactStage S hS side i Q,
      ‖chartCore S hS side i Q hQ hQU c m s‖ ≤ F * ‖insertion S hS side i Q circle0 m s‖ ∧
      ‖insertion S hS side i Q circle0 m s‖ ≤ G * ‖chartCore S hS side i Q hQ hQU c m s‖ := by
  have h := P038.ChartBoundsTransfer.two_sided («A» := A) (i := i) (K := Q) (r := 12) (t := 12) (m := m)
    (insertion S hS side i Q circle0 m) (rawGraph S hS side i Q hQ hQU m)
    c (matrix S hS side i) (inverseMatrix S hS side i)
    (matrix_smooth S hS side i) (inverseMatrix_smooth S hS side i)
    (raw_core_two_sided S hS side i Q hQ hQU c circle0 m)
    (fun s => chartCore_inverse S hS side i Q hQ hQU c m s)
  obtain ⟨Fwd,Rev,hFwd,hRev,hbound⟩ := h
  refine ⟨Fwd,Rev,hFwd,hRev,?_⟩
  intro s
  exact hbound s

end P038.BoundarySobolev
