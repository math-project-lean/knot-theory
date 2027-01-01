import OriginalOutgoingNormalAxis
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceCapBranchedCarrier
open SourceCapNativeTubeDiffeomorph SourceCapFilledTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem originalOutgoingChart_physicalSpeed (hn : 0<n) (p : CapSurface x)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (α : ℝ → CapSmoothFullDomain x d p) (t : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffAt 𝓘(ℝ,ℝ) NativeCapProductModel 1 α t →
    let f := (capFullChartMap x d n p : CapSmoothFullDomain x d p → CapFilledCarrier x d n)
    let v := mfderiv 𝓘(ℝ,ℝ) NativeCapProductModel α t 1
    Real.sqrt (g (f (α t)) (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (f∘α) t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (f∘α) t 1)) =
      Real.sqrt (g (f (α t)) (mfderiv NativeCapProductModel (𝓡∂ 4) f (α t) v) (mfderiv NativeCapProductModel (𝓡∂ 4) f (α t) v)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro reg f v
  have hd := mfderiv_comp t ((capFullChartMap_smooth x d n hn p).mdifferentiable (by simp) _) (reg.mdifferentiableAt (by simp))
  have hv := congrArg (fun L=>L (1:ℝ)) hd
  exact congrArg (fun w : E4=>Real.sqrt (g (f (α t)) w w)) hv
#print axioms originalOutgoingChart_physicalSpeed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
