import KnotHolonomy.ContractRevision20261109.SourceActualCapFilledMetricCoordinates
import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeRootMetric

/-! A native positive smooth tangent tensor on an actual open part of the
SAME filled cap. The chart, its inverse, and the locally generated unit root
are the concrete ones already constructed. The original branch projection
is preserved; no Raw instance or global metric is inferred here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapFilledNativeMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryNormal SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceActualCapNativeBoundaryGerm
open SourceActualCapNativeHalfMetric SourceActualCapNativeRootMetric
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph
open SourceActualCapFilledMetricCoordinates

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capFilledNativeMetricRegion (p : CapSurface x) (e : NativeCollarRoot x d) :
    Set (capFilledSmoothTubeImage x d n hn p) :=
  {y | (capFilledPositiveCoordinates x d n hn p y).1 ∈ capIntrinsicCollarRegion x d ∧
    capFilledCollarCoordinates x d n hn p y ∈ e.source}

theorem capFilledNativeMetricRegion_isOpen (p : CapSurface x) (e : NativeCollarRoot x d) :
    IsOpen (capFilledNativeMetricRegion x d n hn p e) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hb : {z : capFilledSmoothTubeImage x d n hn p |
      (capFilledPositiveCoordinates x d n hn p z).1 ∈ capIntrinsicCollarRegion x d} ∈ 𝓝 y :=
    ((capFilledPositiveCoordinates_smooth x d n hn p).fst.continuous.continuousAt).preimage_mem_nhds
      ((capIntrinsicCollarRegion_isOpen x d).mem_nhds hy.1)
  have he : {z : capFilledSmoothTubeImage x d n hn p |
      capFilledCollarCoordinates x d n hn p z ∈ e.source} ∈ 𝓝 y :=
    (capFilledCollarCoordinates_smoothAt x d n hn p y hy.1).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hy.2)
  exact inter_mem hb he

def capFilledNativeTensor (p : CapSurface x) (e : NativeCollarRoot x d)
    (y : capFilledSmoothTubeImage x d n hn p) :
    letI := capFilledChartedSpace x d n hn
    TangentSpace (𝓡∂ 4) y →L[ℝ] TangentSpace (𝓡∂ 4) y →L[ℝ] ℝ := by
  letI := capFilledChartedSpace x d n hn
  let D := mfderiv (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) y
  let g := capNativeRootTensor x d e (capFilledCollarCoordinates x d n hn p y)
  exact (D.precomp ℝ).comp (g.comp D)

theorem capFilledNativeTensor_apply (p : CapSurface x) (e : NativeCollarRoot x d)
    (y : capFilledSmoothTubeImage x d n hn p) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capFilledNativeTensor x d n hn p e y u v =
      capNativeRootTensor x d e (capFilledCollarCoordinates x d n hn p y)
        (mfderiv (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) y u)
        (mfderiv (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) y v) := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  rfl

theorem capFilledNativeTensor_symmetric (p : CapSurface x) (e : NativeCollarRoot x d)
    (y : capFilledSmoothTubeImage x d n hn p) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capFilledNativeTensor x d n hn p e y u v = capFilledNativeTensor x d n hn p e y v u := by
  letI := capFilledChartedSpace x d n hn
  intro u v
  rw [capFilledNativeTensor_apply,capFilledNativeTensor_apply]
  exact capNativeRootTensor_symmetric x d e (capFilledCollarCoordinates x d n hn p y)
    (mfderiv (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) y u)
    (mfderiv (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) y v)

theorem capFilledNativeTensor_positive (p : CapSurface x) (e : NativeCollarRoot x d)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : y ∈ capFilledNativeMetricRegion x d n hn p e)
    (hdepth : (e (capFilledCollarCoordinates x d n hn p y)).1.2.val < capCollarWidth x d) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) y, u ≠ 0 → 0 < capFilledNativeTensor x d n hn p e y u u := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u hu
  have hDu : mfderiv (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) y u ≠ 0 := by
    intro hzero
    exact hu ((capFilledCollarCoordinates_derivative_injective x d n hn p y hy.1)
      (hzero.trans (map_zero _).symm))
  rw [capFilledNativeTensor_apply]
  exact capNativeRootTensor_positive x d e _ hy.2 hdepth _ hDu

theorem capFilledNativeTensor_quadratic_smooth (p : CapSurface x) (e : NativeCollarRoot x d) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffOn (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) (capFilledSmoothTubeImage x d n hn p) =>
        capFilledNativeTensor x d n hn p e z.proj z.2 z.2)
      {z | z.proj ∈ capFilledNativeMetricRegion x d n hn p e} := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let O := capFilledNativeMetricRegion x d n hn p e
  have hO : IsOpen O := capFilledNativeMetricRegion_isOpen x d n hn p e
  have hf : ContMDiffOn (𝓡∂ 4) CollarNormalModel ∞
      (capFilledCollarCoordinates x d n hn p) O := fun y hy =>
    (capFilledCollarCoordinates_smoothAt x d n hn p y hy.1).contMDiffWithinAt
  have hT := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hO.uniqueMDiffOn
  have hQ := (capNativeRootTensor_quadratic_smooth x d e).comp hT (fun z hz => hz.2)
  apply hQ.congr
  intro z hz
  have hD : tangentMapWithin (𝓡∂ 4) CollarNormalModel
      (capFilledCollarCoordinates x d n hn p) O z =
      tangentMap (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) z :=
    tangentMapWithin_eq_tangentMap (hO.uniqueMDiffOn z.proj hz)
      ((capFilledCollarCoordinates_smoothAt x d n hn p z.proj hz.1).mdifferentiableAt (by simp))
  change capFilledNativeTensor x d n hn p e z.proj z.2 z.2 =
    capNativeRootTensor x d e
      (tangentMapWithin (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) O z).proj
      (tangentMapWithin (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) O z).2
      (tangentMapWithin (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) O z).2
  rw [hD]
  rfl

#print axioms capFilledNativeTensor_positive
#print axioms capFilledNativeTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceActualCapFilledNativeMetric
