import BoundaryLinearAdapters
import BoundaryPhysicalFrames
import BoundaryStageProjections
import GeometryChartMatrixTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 80000
set_option synthInstance.maxHeartbeats 60000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteJets
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open P033OriginalBoundaryNegativeDual BoundaryActualSobolev
open P038.BoundaryStageProjections P038.BoundaryCoordinates P038.BoundaryPhysicalFrames P038.Cutoffs
namespace P038.BoundarySobolev
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "E" => BoundaryI01Atlas.E3


def matrix (i : (A).Chart) (x : E) : NativeE 12 →L[ℝ] NativeE 12 :=
  P038.BoundaryLinearAdapters.forwardMatrix (P038.BoundaryPhysicalFrames.physical (K := K) (d := d) (n := n) (omega := omega) S hS side i x)

def inverseMatrix (i : (A).Chart) (x : E) : NativeE 12 →L[ℝ] NativeE 12 :=
  P038.BoundaryLinearAdapters.inverseMatrix (P038.BoundaryPhysicalFrames.physicalInverse (K := K) (d := d) (n := n) (omega := omega) S hS side i x)

theorem matrix_smooth (i : (A).Chart) : ContDiffOn ℝ ∞ (matrix S hS side i) ((A).domain i) :=
  (physical_smooth S hS side i).clm_comp contDiffOn_const

theorem inverseMatrix_smooth (i : (A).Chart) : ContDiffOn ℝ ∞ (inverseMatrix S hS side i) ((A).domain i) :=
  contDiffOn_const.clm_comp (physicalInverse_smooth S hS side i)

theorem matrix_inverse (i : (A).Chart) (x : E) (hx : x ∈ (A).domain i) (v : NativeE 12) :
    inverseMatrix S hS side i x (matrix S hS side i x v) = v := by
  change readout (physicalInverse S hS side i x (physical S hS side i x (readout.symm v))) = v
  rw [inverse_physical S hS side i x hx,readout.apply_symm_apply]


end P038.BoundarySobolev
