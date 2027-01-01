import OriginalOutgoingPhysicalChartReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapFilledTubeDiffeomorph
open SourceCapHalfspaceModel SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem originalOutgoingFullNormalPacket (hn : 0<n) (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ e : Diffeomorph NativeCapProductModel (𝓡∂ 4)
      (CapSmoothFullDomain x d p) (capFilledSmoothTubeImage x d n hn p) ∞,
      (∀ q,(e q).val=capFullChartMap x d n p q) ∧
      (∀ q,(e q).val∈range (capBranchInclusion x d n) ↔ q.2.val=0) ∧
      (∀ q,capBranchedProjection x d n (e q).val=
        capLocalNativeTube x d p (capFullLocalProductCover x d n p q)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact ⟨capFilledTubeDiffeomorph x d n hn p,fun _=>rfl,
    originalOutgoingFullChart_axis_iff x d n p,capBranchedProjection_chart x d n p⟩
#print axioms originalOutgoingFullNormalPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
