import P037IncomingPairedCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingCenter
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
open P037IncomingOriginalCap P037IncomingGeometry P030ExactHodge
open P037IncomingPaired
#check incomingOriginalChart

theorem centered_mem (p : incomingCapBall) : p.val∈(incomingOriginalChart p).source := by
  change p.val∈(openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall p).target
  rw [openInclusionPartialDiffeomorph_target]
  exact p.property

#print axioms centered_mem

theorem centered_original_point (p : incomingCapBall) : incomingOriginalChart p p.val=p := by
  apply Subtype.ext
  exact original_point_value p p.val (centered_mem p)

#print axioms centered_original_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingCenter
