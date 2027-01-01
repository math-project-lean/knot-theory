import BoundaryRawNorms
import GeometryTargetPhysicalNorms
import BoundaryEnergyAllVolume

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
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

/-- The literal original physical Hm insertion, restricted only by its
original compact-stage submodule. -/
def insertion (circle0 : Circle) (m : ℕ) :
    boundaryCompactStage S hS side i Q →ₗ[ℝ] Hm S hS side circle0 m :=
  (hmInsertion S hS side circle0 m).comp (boundaryCompactStage S hS side i Q).subtype

theorem insertion_norm_sq (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i)
    (c : NativeCutoff A i Q) (circle0 : Circle) (m : ℕ) (s : boundaryCompactStage S hS side i Q) :
    ‖insertion S hS side i Q circle0 m s‖^2 = localPairEnergy S hS side i Q c m s := by
  rw [localPairEnergy_integral S hS side i Q hQ hQU c m s]
  exact P038.BoundaryDensity.originalBoundaryHm_norm_sq_orderFactor S hS side i Q hQ hQU circle0 m s

theorem raw_core_two_sided (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i)
    (c : NativeCutoff A i Q) (circle0 : Circle) (m : ℕ) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s : boundaryCompactStage S hS side i Q,
      ‖rawGraph S hS side i Q hQ hQU m s‖ ≤ F * ‖insertion S hS side i Q circle0 m s‖ ∧
      ‖insertion S hS side i Q circle0 m s‖ ≤ G * ‖rawGraph S hS side i Q hQ hQU m s‖ := by
  exact P038.NormSquareBounds.transfer
    (insertion S hS side i Q circle0 m) (rawGraph S hS side i Q hQ hQU m)
    (localPairEnergy S hS side i Q c m)
    (insertion_norm_sq S hS side i Q hQ hQU c circle0 m)
    (P038.BoundaryRawNorms.finite_graph_two_sided S hS side i Q hQ hQU c m)

end P038.BoundarySobolev
