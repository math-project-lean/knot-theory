import KnotHolonomy.ContractRevision20261109.SourceCapCommonMetricCompatibility

/-! The actual original-S metric on one open neighbourhood of the cap
boundary. The full-axis fields and the common punctured field agree on
their overlap. No arbitrary global cap metric is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapMatchedCollarMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBoundaryRootData SourceCapAmbientNativeMetric SourceCapCoherentNativeMetric
open SourceCapPuncturedSpherePhysical SourceCapAmbientSphereMetric SourceCapAmbientSphereSmooth
open SourceCapCommonMetricCompatibility
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capMatchedCollarOpen : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  capNativeMetricUnion x d n hn ⊔ capPuncturedSphereOpen x d n

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

def capMatchedCollarTensor (k : Circle) (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ := by
  letI := capFilledChartedSpace x d n hn
  classical
  exact if z ∈ capNativeMetricUnion x d n hn then capCoherentNativeTensor x d n hn z
    else capAmbientSphereTensor x d n hn S k z

theorem capMatchedCollarTensor_on_native (k : Circle) (z : CapFilledCarrier x d n)
    (hz : z ∈ capNativeMetricUnion x d n hn) :
    letI := capFilledChartedSpace x d n hn
    capMatchedCollarTensor x d n hn S k z = capCoherentNativeTensor x d n hn z := by
  letI := capFilledChartedSpace x d n hn
  classical
  simp only [capMatchedCollarTensor,if_pos hz]

variable (hS : S.GeometryConditions)

include hS in
theorem capMatchedCollarTensor_on_common (k : Circle) (z : CapFilledCarrier x d n)
    (hz : z ∈ capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    capMatchedCollarTensor x d n hn S k z = capAmbientSphereTensor x d n hn S k z := by
  letI := capFilledChartedSpace x d n hn
  classical
  by_cases hN : z ∈ capNativeMetricUnion x d n hn
  · exact (capMatchedCollarTensor_on_native x d n hn S k z hN).trans
      (capCoherentNativeTensor_common_eq x d n hn S hS k z hN hz)
  · simp only [capMatchedCollarTensor,if_neg hN]

include hS in
theorem capMatchedCollarTensor_on_window (k : Circle) (i : CapMetricLabel x d n)
    (z : CapFilledCarrier x d n) (hz : z ∈ capAmbientMetricWindow x d n hn i.1 i.2) :
    letI := capFilledChartedSpace x d n hn
    capMatchedCollarTensor x d n hn S k z = capAmbientNativeTensor x d n hn i.1 i.2 z := by
  letI := capFilledChartedSpace x d n hn
  exact (capMatchedCollarTensor_on_native x d n hn S k z
    ((capNativeMetricUnion_mem x d n hn z).mpr ⟨i,hz⟩)).trans
    (capCoherentNativeTensor_on_window x d n hn S hS i z hz)

include hS in
theorem capMatchedCollarTensor_positive (k : Circle) (z : CapFilledCarrier x d n)
    (hz : z ∈ capMatchedCollarOpen x d n hn) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) z, u ≠ 0 → 0 < capMatchedCollarTensor x d n hn S k z u u := by
  letI := capFilledChartedSpace x d n hn
  intro u hu
  rcases hz with hN | hC
  · rw [capMatchedCollarTensor_on_native x d n hn S k z hN]
    exact capCoherentNativeTensor_positive x d n hn S hS z hN u hu
  · rw [capMatchedCollarTensor_on_common x d n hn S hS k z hC]
    exact capAmbientSphereTensor_positive x d n hn S k z hC u hu

include hS in
theorem capMatchedCollarTensor_symmetric (k : Circle) (z : CapFilledCarrier x d n)
    (hz : z ∈ capMatchedCollarOpen x d n hn) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) z,
      capMatchedCollarTensor x d n hn S k z u v = capMatchedCollarTensor x d n hn S k z v u := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  rcases hz with hN | hC
  · rw [capMatchedCollarTensor_on_native x d n hn S k z hN]
    exact capCoherentNativeTensor_symmetric x d n hn S hS z hN u v
  · rw [capMatchedCollarTensor_on_common x d n hn S hS k z hC]
    exact capAmbientSphereTensor_symmetric x d n hn S k z u v

include hS in
theorem capMatchedCollarTensor_quadratic_smooth (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) =>
        capMatchedCollarTensor x d n hn S k z.proj z.2 z.2)
      {z | z.proj ∈ capMatchedCollarOpen x d n hn} := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hπ : ContMDiff (𝓡∂ 4).tangent (𝓡∂ 4) ∞
      (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => z.proj) := contMDiff_proj _
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rcases hz with hN | hC
  · have hV : {w : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) |
        w.proj ∈ capNativeMetricUnion x d n hn} ∈ 𝓝 z :=
      ((capNativeMetricUnion x d n hn).isOpen.preimage hπ.continuous).mem_nhds hN
    have hA := (capCoherentNativeTensor_quadratic_smooth x d n hn S hS z hN).contMDiffAt hV
    apply hA.congr_of_eventuallyEq
    filter_upwards [hV] with w hw
    exact congrArg (fun L => L w.2 w.2)
      (capMatchedCollarTensor_on_native x d n hn S k w.proj hw)
  · have hV : {w : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) |
        w.proj ∈ capPuncturedSphereOpen x d n} ∈ 𝓝 z :=
      ((capPuncturedSphereOpen x d n).isOpen.preimage hπ.continuous).mem_nhds hC
    have hA := (capAmbientSphereTensor_quadratic_smooth x d n hn S hS k z hC).contMDiffAt hV
    apply hA.congr_of_eventuallyEq
    filter_upwards [hV] with w hw
    exact congrArg (fun L => L w.2 w.2)
      (capMatchedCollarTensor_on_common x d n hn S hS k w.proj hw)

#print axioms capMatchedCollarTensor_on_window
#print axioms capMatchedCollarTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceCapMatchedCollarMetric
