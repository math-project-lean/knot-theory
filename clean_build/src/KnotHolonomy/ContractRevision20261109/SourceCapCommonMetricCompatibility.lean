import KnotHolonomy.ContractRevision20261109.SourceCapAmbientSphereSmooth

/-! The coherent full-axis metric and the actual common punctured
original-S metric agree on their actual overlap. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapCommonMetricCompatibility
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBoundaryRootData SourceCapAmbientNativeMetric SourceCapMetricOpenRestriction
open SourceCapCommonMetricRestriction SourceOpenMetricEquality SourceMetricPullbackCalculus
open SourceCapCoherentNativeMetric SourceCapCommonCollarExtension SourceCapAmbientSphereMetric
open SourceCapPuncturedSpherePhysical SourceCapPuncturedSphereMetric
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

theorem capAmbientSphereTensor_common_on_open (p : CapSurface x) (R : CapMetricRootData x d n)
    (k : Circle) (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ a : U, a.val ∈ capAmbientMetricWindow x d n hn p R)
    (hC : ∀ a : U, a.val ∈ range (capCoverInclusion x d n)) (y : U) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capAmbientSphereTensor x d n hn S k y.val
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → CapFilledCarrier x d n) y u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → CapFilledCarrier x d n) y v) =
      capPuncturedSphereTensor x d n hn S (capOpenToSphere x d n hn p R U hW hC y)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capOpenToSphere x d n hn p R U hW hC) y u)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capOpenToSphere x d n hn p R U hW hC) y v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u v
  have hy : y.val ∈ capPuncturedSphereOpen x d n :=
    (capOpenToSphere x d n hn p R U hW hC y).property
  exact open_metric_square (𝓡∂ 4) (𝓡 4) U (capPuncturedSphereOpen x d n)
    (capExtendedSpherePhysical x d n hn S k) (capPuncturedSpherePhysical x d n S)
    (fun z => (capExtendedSpherePhysical_value x d n hn S k z).symm)
    (capOpenToSphere x d n hn p R U hW hC)
    (capOpenToSphere_val x d n hn p R U hW hC)
    S.metricData.metric.tensor y
    (((capExtendedSpherePhysical_smoothOn x d n hn S k y.val hy).contMDiffAt
      ((capPuncturedSphereOpen x d n).isOpen.mem_nhds hy)).mdifferentiableAt (by simp))
    ((capPuncturedSpherePhysical_smooth x d n hn S _).mdifferentiableAt (by simp))
    ((capOpenToSphere_smooth x d n hn p R U hW hC y).mdifferentiableAt (by simp)) u v

variable (hS : S.GeometryConditions)

include hS in
theorem capNativeTensor_eq_sphere_on_open (p : CapSurface x) (R : CapMetricRootData x d n)
    (k : Circle) (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ a : U, a.val ∈ capAmbientMetricWindow x d n hn p R)
    (hC : ∀ a : U, a.val ∈ range (capCoverInclusion x d n)) (y : U) :
    letI := capFilledChartedSpace x d n hn
    capAmbientNativeTensor x d n hn p R y.val = capAmbientSphereTensor x d n hn S k y.val := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  refine open_metric_eq_at (𝓡∂ 4) U (capAmbientNativeTensor x d n hn p R)
    (capAmbientSphereTensor x d n hn S k) y ?_
  intro u v
  exact (capAmbientNativeTensor_common_on_open x d n hn S hS p R U hW hC y u v).trans
    (capAmbientSphereTensor_common_on_open x d n hn S p R k U hW hC y u v).symm

include hS in
theorem capNativeTensor_eq_sphere (p : CapSurface x) (R : CapMetricRootData x d n)
    (k : Circle) (z : CapFilledCarrier x d n)
    (hW : z ∈ capAmbientMetricWindow x d n hn p R) (hC : z ∈ capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    capAmbientNativeTensor x d n hn p R z = capAmbientSphereTensor x d n hn S k z := by
  letI := capFilledChartedSpace x d n hn
  let U := capAmbientMetricWindow x d n hn p R ⊓ capPuncturedSphereOpen x d n
  exact capNativeTensor_eq_sphere_on_open x d n hn S hS p R k U
    (fun a => a.property.1) (fun a => a.property.2.1) ⟨z,hW,hC⟩

include hS in
theorem capCoherentNativeTensor_common_eq (k : Circle) (z : CapFilledCarrier x d n)
    (hN : z ∈ capNativeMetricUnion x d n hn) (hC : z ∈ capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    capCoherentNativeTensor x d n hn z = capAmbientSphereTensor x d n hn S k z := by
  letI := capFilledChartedSpace x d n hn
  let i := capNativeMetricChoice x d n hn z hN
  have hi : z ∈ capAmbientMetricWindow x d n hn i.1 i.2 := capNativeMetricChoice_mem x d n hn z hN
  exact (capCoherentNativeTensor_on_window x d n hn S hS i z hi).trans
    (capNativeTensor_eq_sphere x d n hn S hS i.1 i.2 k z hi hC)

#print axioms capCoherentNativeTensor_common_eq
end KnotHolonomy.ContractRevision20261109.SourceCapCommonMetricCompatibility
