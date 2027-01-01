import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09FilledChartGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09TangentialTraceCoefficient
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Manifold
open scoped Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "IF" => 𝓡∂ 4

/-- Exact comparison at the same boundary sample, including its outward
minus sign rather than a separately chosen boundary orientation. -/
theorem outwardCalibration_eq_negative_filled (p : Bc) (u : Fin 3 → ℝ) :
    outwardBoundarySign x d n hn p u = -filledSign x d n p.val (tangentialInsertCLM4 u) := by
  unfold outwardBoundarySign filledSign actualBoundaryCoordinateCalibration
  change -(actualFilledCoordinateCalibration x d n p.val (actualBoundaryModelInsert u)) =
    -(actualFilledCoordinateCalibration x d n p.val ((IF).symm ((IF) (actualBoundaryModelInsert u))))
  rw [(IF).left_inv]

#print axioms outwardCalibration_eq_negative_filled
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
