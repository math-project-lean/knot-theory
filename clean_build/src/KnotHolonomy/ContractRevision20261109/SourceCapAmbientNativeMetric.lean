import KnotHolonomy.ContractRevision20261109.SourceCapAmbientMetricCoordinates

/-! Full local metrics on the tangent spaces of the SAME ambient filled
cap. The domain is exactly the image of the actual root window; the
open-subtype derivatives are retained in the readback. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAmbientNativeMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceActualCapFilledMetricCoordinates
open SourceActualCapFilledNativeMetric SourceActualCapFilledBoundaryMetric
open SourceCapBoundaryRootData SourceCapMetricWindow SourceCapAmbientMetricCoordinates
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledTubeDiffeomorph

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capAmbientMetricWindow (p : CapSurface x) (R : CapMetricRootData x d n) :
    TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨Subtype.val '' capRootMetricWindow x d n hn p R,
    (capFilledSmoothTubeImage x d n hn p).isOpen.isOpenMap_subtype_val _
      (capRootMetricWindow_open x d n hn p R)⟩

def capAmbientWindowToTube (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capAmbientMetricWindow x d n hn p R) : capFilledSmoothTubeImage x d n hn p :=
  ⟨y.val,by
    obtain ⟨a,ha,he⟩ := y.property
    exact he ▸ a.property⟩

theorem capAmbientWindowToTube_mem (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capAmbientMetricWindow x d n hn p R) :
    capAmbientWindowToTube x d n hn p R y ∈ capRootMetricWindow x d n hn p R := by
  obtain ⟨a,ha,he⟩ := y.property
  have h : a = capAmbientWindowToTube x d n hn p R y := Subtype.ext he
  exact h ▸ ha

theorem capAmbientWindowToTube_smooth (p : CapSurface x) (R : CapMetricRootData x d n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (capAmbientWindowToTube x d n hn p R) := by
  letI := capFilledChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (capFilledSmoothTubeImage x d n hn p) _).mp
  exact contMDiff_subtype_val

def capAmbientNativeTensor (p : CapSurface x) (R : CapMetricRootData x d n)
    (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ := by
  letI := capFilledChartedSpace x d n hn
  let D := mfderiv (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) z
  let g := capNativeRootTensor x d R.root (capAmbientCollarCoordinates x d n hn p z)
  exact (D.precomp ℝ).comp (g.comp D)

theorem capAmbientNativeTensor_apply (p : CapSurface x) (R : CapMetricRootData x d n)
    (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) z,
    capAmbientNativeTensor x d n hn p R z u v =
      capNativeRootTensor x d R.root (capAmbientCollarCoordinates x d n hn p z)
        (mfderiv (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) z u)
        (mfderiv (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) z v) := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  rfl

theorem capAmbientNativeTensor_symmetric (p : CapSurface x) (R : CapMetricRootData x d n)
    (z : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) z,
    capAmbientNativeTensor x d n hn p R z u v = capAmbientNativeTensor x d n hn p R z v u := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  rw [capAmbientNativeTensor_apply,capAmbientNativeTensor_apply]
  exact capNativeRootTensor_symmetric x d R.root (capAmbientCollarCoordinates x d n hn p z)
    (mfderiv (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) z u)
    (mfderiv (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) z v)

theorem capAmbientNativeTensor_positive (p : CapSurface x) (R : CapMetricRootData x d n)
    (z : CapFilledCarrier x d n) (hz : z ∈ capAmbientMetricWindow x d n hn p R) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) z, u ≠ 0 → 0 < capAmbientNativeTensor x d n hn p R z u u := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u hu
  let y := capAmbientWindowToTube x d n hn p R ⟨z,hz⟩
  have hy := capAmbientWindowToTube_mem x d n hn p R ⟨z,hz⟩
  have hDu : mfderiv (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) z u ≠ 0 := by
    intro hzero
    exact hu ((capAmbientCollarCoordinates_derivative_injective x d n hn p y hy.1.1)
      (hzero.trans (map_zero _).symm))
  have hsrc : capAmbientCollarCoordinates x d n hn p z ∈ R.root.source := by
    change capAmbientCollarCoordinates x d n hn p y.val ∈ R.root.source
    rw [capAmbientCollarCoordinates_value]
    exact R.source_on ⟨hy.1.2,mem_univ _⟩
  have hdepth : (R.root (capAmbientCollarCoordinates x d n hn p z)).1.2.val < capCollarWidth x d := by
    change (R.root (capAmbientCollarCoordinates x d n hn p y.val)).1.2.val < capCollarWidth x d
    rw [capAmbientCollarCoordinates_value]
    exact capMetricRoot_depth x d n R _ hy.1.2
  rw [capAmbientNativeTensor_apply]
  exact capNativeRootTensor_positive x d R.root (capAmbientCollarCoordinates x d n hn p z)
    hsrc hdepth (mfderiv (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) z u) hDu

theorem capAmbientNativeTensor_quadratic_smooth (p : CapSurface x) (R : CapMetricRootData x d n) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) =>
        capAmbientNativeTensor x d n hn p R z.proj z.2 z.2)
      {z | z.proj ∈ capAmbientMetricWindow x d n hn p R} := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let O := capAmbientMetricWindow x d n hn p R
  have hf : ContMDiffOn (𝓡∂ 4) CollarNormalModel ∞
      (capAmbientCollarCoordinates x d n hn p) O := by
    intro z hz
    let y := capAmbientWindowToTube x d n hn p R ⟨z,hz⟩
    exact (capAmbientCollarCoordinates_smoothAt x d n hn p y
      (capAmbientWindowToTube_mem x d n hn p R ⟨z,hz⟩).1.1).contMDiffWithinAt
  have hT := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) O.isOpen.uniqueMDiffOn
  have hQ := (capNativeRootTensor_quadratic_smooth x d R.root).comp hT (by
    intro z hz
    let y := capAmbientWindowToTube x d n hn p R ⟨z.proj,hz⟩
    have hy := capAmbientWindowToTube_mem x d n hn p R ⟨z.proj,hz⟩
    change capAmbientCollarCoordinates x d n hn p y.val ∈ R.root.source
    rw [capAmbientCollarCoordinates_value]
    exact R.source_on ⟨hy.1.2,mem_univ _⟩)
  apply hQ.congr
  intro z hz
  let y := capAmbientWindowToTube x d n hn p R ⟨z.proj,hz⟩
  have hy := capAmbientWindowToTube_mem x d n hn p R ⟨z.proj,hz⟩
  have hD : tangentMapWithin (𝓡∂ 4) CollarNormalModel
      (capAmbientCollarCoordinates x d n hn p) O z =
      tangentMap (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) z :=
    tangentMapWithin_eq_tangentMap (O.isOpen.uniqueMDiffOn z.proj hz)
      ((capAmbientCollarCoordinates_smoothAt x d n hn p y hy.1.1).mdifferentiableAt (by simp))
  change capAmbientNativeTensor x d n hn p R z.proj z.2 z.2 =
    capNativeRootTensor x d R.root
      (tangentMapWithin (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) O z).proj
      (tangentMapWithin (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) O z).2
      (tangentMapWithin (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) O z).2
  rw [hD]
  rfl

#print axioms capAmbientNativeTensor_positive
#print axioms capAmbientNativeTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceCapAmbientNativeMetric
