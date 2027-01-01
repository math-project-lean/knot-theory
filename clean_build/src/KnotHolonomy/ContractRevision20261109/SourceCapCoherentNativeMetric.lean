import KnotHolonomy.ContractRevision20261109.SourceCapMetricAxisOverlap

/-! A single metric on the actual union of the generated full-axis
windows. The locally chosen fields agree by the same original-S overlap
theorem, so this choice does not change the tensor on any window. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapCoherentNativeMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBoundaryRootData SourceCapMetricWindow SourceCapMetricPuncturedCompatibility
open SourceCapAmbientNativeMetric SourceCapMetricAxisOverlap SourceActualCapBoundaryAxisMetric
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev CapMetricLabel := CapSurface x × CapMetricRootData x d n

def capNativeMetricUnion : TopologicalSpace.Opens (CapFilledCarrier x d n) := by
  let U : CapMetricLabel x d n → TopologicalSpace.Opens (CapFilledCarrier x d n) :=
    fun i => capAmbientMetricWindow x d n hn i.1 i.2
  exact ⟨⋃ i, (U i : Set (CapFilledCarrier x d n)),
    isOpen_iUnion (fun i => (U i).isOpen)⟩

theorem capNativeMetricUnion_mem (z : CapFilledCarrier x d n) :
    z ∈ capNativeMetricUnion x d n hn ↔
      ∃ i : CapMetricLabel x d n, z ∈ capAmbientMetricWindow x d n hn i.1 i.2 := by
  exact mem_iUnion

def capNativeMetricChoice (z : CapFilledCarrier x d n) (hz : z ∈ capNativeMetricUnion x d n hn) :
    CapMetricLabel x d n :=
  Classical.choose ((capNativeMetricUnion_mem x d n hn z).mp hz)

theorem capNativeMetricChoice_mem (z : CapFilledCarrier x d n)
    (hz : z ∈ capNativeMetricUnion x d n hn) :
    z ∈ capAmbientMetricWindow x d n hn (capNativeMetricChoice x d n hn z hz).1
      (capNativeMetricChoice x d n hn z hz).2 :=
  Classical.choose_spec ((capNativeMetricUnion_mem x d n hn z).mp hz)

def capCoherentNativeTensor (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ := by
  letI := capFilledChartedSpace x d n hn
  classical
  exact if hz : z ∈ capNativeMetricUnion x d n hn then
    capAmbientNativeTensor x d n hn (capNativeMetricChoice x d n hn z hz).1
      (capNativeMetricChoice x d n hn z hz).2 z
    else 0

theorem capBoundaryAxisPoint_mem_metricUnion (k : Circle) :
    (capBoundaryAxisPoint x d n hn k).val ∈ capNativeMetricUnion x d n hn := by
  apply (capNativeMetricUnion_mem x d n hn _).mpr
  refine ⟨⟨capBoundaryAxisBase x d k,capActualBoundaryRoot x d n hn k⟩,?_⟩
  exact ⟨capBoundaryAxisPoint x d n hn k,capActualBoundaryRoot_window_contains x d n hn k,rfl⟩

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem capCoherentNativeTensor_on_window (i : CapMetricLabel x d n)
    (z : CapFilledCarrier x d n) (hz : z ∈ capAmbientMetricWindow x d n hn i.1 i.2) :
    letI := capFilledChartedSpace x d n hn
    capCoherentNativeTensor x d n hn z = capAmbientNativeTensor x d n hn i.1 i.2 z := by
  letI := capFilledChartedSpace x d n hn
  classical
  have hg : z ∈ capNativeMetricUnion x d n hn := (capNativeMetricUnion_mem x d n hn z).mpr ⟨i,hz⟩
  rw [capCoherentNativeTensor,dif_pos hg]
  exact capAmbientNativeTensor_axis_overlap x d n hn S hS
    (capNativeMetricChoice x d n hn z hg).1 i.1
    (capNativeMetricChoice x d n hn z hg).2 i.2 z
    (capNativeMetricChoice_mem x d n hn z hg) hz

include hS in
theorem capCoherentNativeTensor_positive (z : CapFilledCarrier x d n)
    (hz : z ∈ capNativeMetricUnion x d n hn) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) z, u ≠ 0 → 0 < capCoherentNativeTensor x d n hn z u u := by
  letI := capFilledChartedSpace x d n hn
  intro u hu
  let i := capNativeMetricChoice x d n hn z hz
  have hi : z ∈ capAmbientMetricWindow x d n hn i.1 i.2 := capNativeMetricChoice_mem x d n hn z hz
  rw [capCoherentNativeTensor_on_window x d n hn S hS i z hi]
  exact capAmbientNativeTensor_positive x d n hn i.1 i.2 z hi u hu

include hS in
theorem capCoherentNativeTensor_symmetric (z : CapFilledCarrier x d n)
    (hz : z ∈ capNativeMetricUnion x d n hn) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) z,
      capCoherentNativeTensor x d n hn z u v = capCoherentNativeTensor x d n hn z v u := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  let i := capNativeMetricChoice x d n hn z hz
  have hi : z ∈ capAmbientMetricWindow x d n hn i.1 i.2 := capNativeMetricChoice_mem x d n hn z hz
  rw [capCoherentNativeTensor_on_window x d n hn S hS i z hi]
  exact capAmbientNativeTensor_symmetric x d n hn i.1 i.2 z u v

include hS in
theorem capCoherentNativeTensor_quadratic_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) =>
        capCoherentNativeTensor x d n hn z.proj z.2 z.2)
      {z | z.proj ∈ capNativeMetricUnion x d n hn} := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hπ : ContMDiff (𝓡∂ 4).tangent (𝓡∂ 4) ∞
      (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => z.proj) := contMDiff_proj _
  intro z hz
  let i := capNativeMetricChoice x d n hn z.proj hz
  have hi : z.proj ∈ capAmbientMetricWindow x d n hn i.1 i.2 :=
    capNativeMetricChoice_mem x d n hn z.proj hz
  have hN : {w : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) |
      w.proj ∈ capAmbientMetricWindow x d n hn i.1 i.2} ∈ 𝓝 z :=
    ((capAmbientMetricWindow x d n hn i.1 i.2).isOpen.preimage hπ.continuous).mem_nhds hi
  have hA := (capAmbientNativeTensor_quadratic_smooth x d n hn i.1 i.2 z hi).contMDiffAt hN
  apply ContMDiffAt.contMDiffWithinAt
  apply hA.congr_of_eventuallyEq
  filter_upwards [hN] with w hw
  exact congrArg (fun L => L w.2 w.2)
    (capCoherentNativeTensor_on_window x d n hn S hS i w.proj hw)

#print axioms capCoherentNativeTensor_on_window
#print axioms capCoherentNativeTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceCapCoherentNativeMetric
