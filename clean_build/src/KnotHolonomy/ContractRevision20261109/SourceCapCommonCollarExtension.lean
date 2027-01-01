import KnotHolonomy.ContractRevision20261109.SourceCapCoherentNativeMetric

/-! The common punctured collar has an actual point, supplied from the
generated boundary-axis window and actual puncture density. Its physical
map is extended as a function on the actual cap, smooth on precisely the
original common collar. No projection smoothness at the axis is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapCommonCollarExtension
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBoundaryRootData SourceCapMetricWindow SourceCapMetricPuncturedCompatibility
open SourceCapAmbientNativeMetric SourceActualCapBoundaryAxisMetric SourceCapMetricOpenRestriction
open SourceCapPuncturedDensity SourceCapPuncturedSpherePhysical SourceCapPuncturedSphereImmersion
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapSmoothChartReadback SourceOpenRestrictionCalculus

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

include hn in
theorem capPuncturedSphereOpen_nonempty (k : Circle) : Nonempty (capPuncturedSphereOpen x d n) := by
  let p := capBoundaryAxisBase x d k
  let R := capActualBoundaryRoot x d n hn k
  let U := capAmbientMetricWindow x d n hn p R
  have hz : (capBoundaryAxisPoint x d n hn k).val ∈ U :=
    ⟨capBoundaryAxisPoint x d n hn k,capActualBoundaryRoot_window_contains x d n hn k,rfl⟩
  obtain ⟨z,hzU,hzC⟩ := mem_closure_iff.mp
    (capCoverInclusion_dense x d n (capBoundaryAxisPoint x d n hn k).val) U U.isOpen hz
  let V : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
    U ⊓ ⟨range (capCoverInclusion x d n),capCoverInclusion_range_isOpen x d n⟩
  exact ⟨capOpenToSphere x d n hn p R V (fun a => a.property.1) (fun a => a.property.2)
    ⟨z,hzU,hzC⟩⟩

def capCommonPuncturedWitness (k : Circle) : capPuncturedSphereOpen x d n :=
  Classical.choice (capPuncturedSphereOpen_nonempty x d n hn k)

def capExtendedSphereProduct (k : Circle) (z : CapFilledCarrier x d n) :
    Complement d.representative × Completion.PositiveTime := by
  classical
  exact if hz : z ∈ capPuncturedSphereOpen x d n then
    capPuncturedSphereProduct x d n ⟨z,hz⟩
    else capPuncturedSphereProduct x d n (capCommonPuncturedWitness x d n hn k)

theorem capExtendedSphereProduct_value (k : Circle) (y : capPuncturedSphereOpen x d n) :
    capExtendedSphereProduct x d n hn k y.val = capPuncturedSphereProduct x d n y := by
  rw [capExtendedSphereProduct,dif_pos y.property]

theorem capExtendedSphereProduct_time_ge_two (k : Circle) (z : CapFilledCarrier x d n)
    (hz : z ∈ capPuncturedSphereOpen x d n) :
    2 ≤ (capExtendedSphereProduct x d n hn k z).2.val := by
  rw [capExtendedSphereProduct_value x d n hn k ⟨z,hz⟩]
  exact capPuncturedSphereProduct_time_ge_two x d n ⟨z,hz⟩

theorem capExtendedSphereProduct_smoothOn (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn (𝓡∂ 4) Completion.ambientEndModel ∞ (capExtendedSphereProduct x d n hn k)
      (capPuncturedSphereOpen x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact smoothOn_of_open_restrict (𝓡∂ 4) Completion.ambientEndModel (capPuncturedSphereOpen x d n)
    (capExtendedSphereProduct x d n hn k)
    ((capPuncturedSphereProduct_smooth x d n hn).congr
      (fun y => capExtendedSphereProduct_value x d n hn k y))

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

def capExtendedSpherePhysical (k : Circle) (z : CapFilledCarrier x d n) :
    ASDGeometry.Complement S.completion :=
  nativeProductEndPoint S.completion true (capExtendedSphereProduct x d n hn k z)

theorem capExtendedSpherePhysical_value (k : Circle) (y : capPuncturedSphereOpen x d n) :
    capExtendedSpherePhysical x d n hn S k y.val = capPuncturedSpherePhysical x d n S y :=
  congrArg (nativeProductEndPoint S.completion true) (capExtendedSphereProduct_value x d n hn k y)

theorem capExtendedSpherePhysical_smoothOn (k : Circle) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ (capExtendedSpherePhysical x d n hn S k)
      (capPuncturedSphereOpen x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (nativeProductEndPoint_contMDiff S.completion true).comp_contMDiffOn
    (capExtendedSphereProduct_smoothOn x d n hn k)

theorem capExtendedSpherePhysical_derivative_injective (k : Circle) (z : CapFilledCarrier x d n)
    (hz : z ∈ capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    Injective (mfderiv (𝓡∂ 4) (𝓡 4) (capExtendedSpherePhysical x d n hn S k) z) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact open_restrict_derivative_injective (𝓡∂ 4) (𝓡 4) (capPuncturedSphereOpen x d n)
    (capExtendedSpherePhysical x d n hn S k) (capPuncturedSpherePhysical x d n S)
    (fun y => (capExtendedSpherePhysical_value x d n hn S k y).symm) ⟨z,hz⟩
    (((capExtendedSpherePhysical_smoothOn x d n hn S k z hz).contMDiffAt
      ((capPuncturedSphereOpen x d n).isOpen.mem_nhds hz)).mdifferentiableAt (by simp))
    (capPuncturedSpherePhysical_derivative_injective x d n hn S ⟨z,hz⟩)

#print axioms capPuncturedSphereOpen_nonempty
#print axioms capExtendedSpherePhysical_derivative_injective
end KnotHolonomy.ContractRevision20261109.SourceCapCommonCollarExtension
