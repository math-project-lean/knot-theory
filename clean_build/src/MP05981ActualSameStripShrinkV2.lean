import KnotHolonomy.ContractRevision20261109.SourceCapCircularStripShrink
import MP05980ActualNegativeBodyConsumerV6
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05981
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceCapAngularNormalBox SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapCircularStripShrink
open MP05976 MP05980
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
variable (n : ℕ) (e : CapSlitCoverFiber x d n)
theorem actual_same_strip_shrink_full (t : I) (p : CapInteriorCore x d) :
    capCircularStripShrink x d a ha haw n e (1,(t,p)) =
      actualFullUpstairsStrip x d a ha haw n e (t,p) := by
  rw [capCircularStripShrink_full]
  change capCoverInclusion x d n _ = capCoverInclusion x d n _
  rw [actualUpstairsStrip_eq_original]
theorem actual_same_strip_shrink_zero (t : I) (p : CapInteriorCore x d) :
    capCircularStripShrink x d a ha haw n e (0,(t,p)) =
      capBranchInclusion x d n p.val :=
  capCircularStripShrink_zero x d a ha haw n e t p
theorem actual_same_strip_shrink_continuous (hn : 0<n) :
    Continuous (capCircularStripShrink x d a ha haw n e) :=
  capCircularStripShrink_continuous x d a ha haw n e hn
#print axioms actual_same_strip_shrink_full
#print axioms actual_same_strip_shrink_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05981
