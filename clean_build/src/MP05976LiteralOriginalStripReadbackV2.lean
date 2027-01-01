import KnotHolonomy.ContractRevision20261109.SourceCapAngularPhaseHomotopy
import KnotHolonomy.ContractRevision20261109.SourceCapCircularParameters
import KnotHolonomy.ContractRevision20261109.SourceCapInwardAngularSlit
import MP05976ActualLiftConsumersV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05976
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceCapAngularNormalBox SourceCapInwardAngularSlit SourceActualCapSlitSheets SourceActualCapCyclicCover
open MP05970
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
/-- Literal equality with the independently replayed original named strip,
not merely agreement of an informal normal-coordinate picture. -/
theorem actualBaseStrip_eq_original : actualBaseStrip x d a ha haw = capCircularOutwardStrip x d a ha haw := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  apply Subtype.ext
  change capAngularNormalPoint x d q.2.val (halfCircleCoordinates a q.1) =
    capAngularNormalPoint x d q.2.val (capOutwardSemicircle x d a ha haw q.1).val
  rw [capOutwardSemicircle_value]
  rfl

theorem actualUpstairsStrip_lifts_original (n : ℕ) (e : CapSlitCoverFiber x d n)
    (q : unitInterval × CapInteriorCore x d) :
    capCyclicCoverProjection x d n (actualUpstairsStrip x d a ha haw n e q) =
      capCircularOutwardStrip x d a ha haw q := by
  rw [actualUpstairsStrip_projection,actualBaseStrip_eq_original]
#print axioms actualBaseStrip_eq_original
#print axioms actualUpstairsStrip_lifts_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05976
