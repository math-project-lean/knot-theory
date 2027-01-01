import BoundaryStageInstances
import BoundarySobolevBounds
import LocalizedDualTransport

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
local notation "J" => insertion S hS side i Q circle0 m
local notation "T" => chartCore S hS side i Q hQ hQU c m

/-- Closed subspace of the original physical Hm, with its inherited norm. -/
abbrev PhysicalStage := P038.LocalizedCompletion.closedStage J
/-- Proved closed range inside the original Euclidean graph completion. -/
abbrev ChartStage := P038.LocalizedCompletion.closedStage T

def equivalence : PhysicalStage S hS side i Q circle0 m ≃L[ℝ]
    ChartStage S hS side i Q hQ hQU c m :=
  P038.ChartBoundsTransfer.fromBounds J T
    (physical_core_two_sided S hS side i Q hQ hQU c circle0 m)

@[simp] theorem equivalence_core (s : boundaryCompactStage S hS side i Q) :
    equivalence S hS side i Q hQ hQU c circle0 m
      (P038.LocalizedCompletion.stageInsertion J s) = P038.LocalizedCompletion.stageInsertion T s :=
  P038.ChartBoundsTransfer.fromBounds_core J T
    (physical_core_two_sided S hS side i Q hQ hQU c circle0 m) s

@[simp] theorem equivalence_inverse_core (s : boundaryCompactStage S hS side i Q) :
    (equivalence S hS side i Q hQ hQU c circle0 m).symm
      (P038.LocalizedCompletion.stageInsertion T s) = P038.LocalizedCompletion.stageInsertion J s := by
  exact (equivalence S hS side i Q hQ hQU c circle0 m).symm_apply_eq.mpr
    (equivalence_core S hS side i Q hQ hQU c circle0 m s).symm

/-- Negative order is the real inverse transpose of this same original map. -/
def negativeEquivalence : StrongDual ℝ (PhysicalStage S hS side i Q circle0 m) ≃L[ℝ]
    StrongDual ℝ (ChartStage S hS side i Q hQ hQU c m) :=
  P038.LocalizedDualTransport.inverseTranspose (equivalence S hS side i Q hQ hQU c circle0 m)

theorem negativeEquivalence_pairing
    (L : StrongDual ℝ (PhysicalStage S hS side i Q circle0 m))
    (u : PhysicalStage S hS side i Q circle0 m) :
    negativeEquivalence S hS side i Q hQ hQU c circle0 m L
      (equivalence S hS side i Q hQ hQU c circle0 m u) = L u :=
  P038.LocalizedDualTransport.inverseTranspose_pairing _ L u

/-- Literal restriction of the original physical strong dual; no new carrier norm. -/
def physicalDualRestriction (L : StrongDual ℝ (Hm S hS side circle0 m)) :
    StrongDual ℝ (PhysicalStage S hS side i Q circle0 m) :=
  L.comp (P038.LocalizedCompletion.closedStage J).subtypeL

theorem originalDual_core_pairing (L : StrongDual ℝ (Hm S hS side circle0 m))
    (s : boundaryCompactStage S hS side i Q) :
    negativeEquivalence S hS side i Q hQ hQU c circle0 m
      (physicalDualRestriction S hS side i Q circle0 m L)
      (P038.LocalizedCompletion.stageInsertion T s) = L (hmInsertion S hS side circle0 m s.val) := by
  rw [← equivalence_core S hS side i Q hQ hQU c circle0 m s,
    negativeEquivalence_pairing]
  rfl

theorem negativeEquivalence_two_sided
    (L : StrongDual ℝ (PhysicalStage S hS side i Q circle0 m)) :
    ‖negativeEquivalence S hS side i Q hQ hQU c circle0 m L‖ ≤
      ‖(equivalence S hS side i Q hQ hQU c circle0 m).symm.toContinuousLinearMap‖ * ‖L‖ ∧
    ‖L‖ ≤ ‖(equivalence S hS side i Q hQ hQU c circle0 m).toContinuousLinearMap‖ *
      ‖negativeEquivalence S hS side i Q hQ hQU c circle0 m L‖ :=
  ⟨P038.LocalizedDualTransport.inverseTranspose_bound _ L,
    P038.LocalizedDualTransport.inverseTranspose_reverse_bound _ L⟩

end P038.BoundarySobolev
