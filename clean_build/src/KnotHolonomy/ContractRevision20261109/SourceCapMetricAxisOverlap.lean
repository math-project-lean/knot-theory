import KnotHolonomy.ContractRevision20261109.SourceCapMetricPuncturedOverlap
import KnotHolonomy.ContractRevision20261109.SourceOpenMetricSmooth

/-! Equality of the actual full tensors across the branch axis, including
the cap boundary. Punctured agreement is extended by density on the actual
tangent bundle; no derivative of q_n at zero is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapMetricAxisOverlap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBoundaryRootData SourceCapAmbientNativeMetric SourceCapMetricPuncturedOverlap
open SourceCapPuncturedDensity SourceOpenRestrictionCalculus SourceOpenMetricEquality SourceOpenMetricSmooth
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem capAmbientNativeTensor_open_quadratic_smooth (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hU : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) U =>
        capAmbientNativeTensor x d n hn p R z.proj.val
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → CapFilledCarrier x d n) z.proj z.2)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → CapFilledCarrier x d n) z.proj z.2)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact open_metric_quadratic_smooth (𝓡∂ 4) (capAmbientNativeTensor x d n hn p R)
    (capAmbientMetricWindow x d n hn p R)
    (capAmbientNativeTensor_quadratic_smooth x d n hn p R) U hU

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem capAmbientNativeTensor_axis_overlap (p q : CapSurface x) (R Q : CapMetricRootData x d n)
    (z : CapFilledCarrier x d n)
    (hp : z ∈ capAmbientMetricWindow x d n hn p R)
    (hq : z ∈ capAmbientMetricWindow x d n hn q Q) :
    letI := capFilledChartedSpace x d n hn
    capAmbientNativeTensor x d n hn p R z = capAmbientNativeTensor x d n hn q Q z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let U := capMetricOverlapOpen x d n hn p q R Q
  have hF₁ : Continuous (openMetricQuadratic (𝓡∂ 4) U (capAmbientNativeTensor x d n hn p R)) :=
    (capAmbientNativeTensor_open_quadratic_smooth x d n hn p R U
      (fun a => a.property.1)).continuous
  have hF₂ : Continuous (openMetricQuadratic (𝓡∂ 4) U (capAmbientNativeTensor x d n hn q Q)) :=
    (capAmbientNativeTensor_open_quadratic_smooth x d n hn q Q U
      (fun a => a.property.2)).continuous
  exact open_metric_eq_of_dense (𝓡∂ 4) U
    (capAmbientNativeTensor x d n hn p R) (capAmbientNativeTensor x d n hn q Q)
    (capAmbientNativeTensor_symmetric x d n hn p R)
    (capAmbientNativeTensor_symmetric x d n hn q Q) hF₁ hF₂
    (range (capCoverInclusion x d n)) (capCoverInclusion_dense x d n)
    (fun a ha hc u v => capAmbientNativeTensor_punctured_overlap x d n hn S hS p q R Q a
      ha.1 ha.2 hc u v) z ⟨hp,hq⟩

#print axioms capAmbientNativeTensor_axis_overlap
end KnotHolonomy.ContractRevision20261109.SourceCapMetricAxisOverlap
