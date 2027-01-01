import OriginalOutgoingConnectorEndpoints
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ) (hn : 0<n)
def outgoing717NativeLift (c : ℝ→CapFilledCarrier x d n)
    (inside : ∀ t,c t∈range (capFullChartMap x d n p)) : ℝ→CapSmoothFullDomain x d p :=
  fun t=>(capFilledSmoothTubeHomeomorph x d n hn p).symm ⟨c t,inside t⟩
theorem outgoing717NativeLift_readback (c : ℝ→CapFilledCarrier x d n)
    (inside : ∀ t,c t∈range (capFullChartMap x d n p)) (t : ℝ) :
    capFullChartMap x d n p (outgoing717NativeLift x d p n hn c inside t)=c t :=
  congrArg Subtype.val ((capFilledSmoothTubeHomeomorph x d n hn p).apply_symm_apply ⟨c t,inside t⟩)
theorem outgoing717NativeLift_C1 (c : ℝ→CapFilledCarrier x d n)
    (inside : ∀ t,c t∈range (capFullChartMap x d n p)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 c →
    ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 (outgoing717NativeLift x d p n hn c inside) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sc
  let lift : ℝ→capFilledSmoothTubeImage x d n hn p := fun t=>⟨c t,inside t⟩
  have sl : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 lift := by
    intro t
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (sc t)
  exact ((capFilledTubeDiffeomorph x d n hn p).symm.contMDiff.of_le (by simp)).comp sl
 theorem outgoing717NativeLift_endpoints
    (c d' : ℝ→CapFilledCarrier x d n)
    (ic : ∀ t,c t∈range (capFullChartMap x d n p))
    (id' : ∀ t,d' t∈range (capFullChartMap x d n p)) (s t : ℝ) (eq : c s=d' t) :
    outgoing717NativeLift x d p n hn c ic s=outgoing717NativeLift x d p n hn d' id' t := by
  apply (capFullChartMap_injective x d n hn p)
  rw [outgoing717NativeLift_readback,outgoing717NativeLift_readback,eq]
#print axioms outgoing717NativeLift_readback
#print axioms outgoing717NativeLift_C1
#print axioms outgoing717NativeLift_endpoints
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
