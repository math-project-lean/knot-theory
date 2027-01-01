import KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus

/-! The SAME full-chart coordinates, now as functions of an ambient
filled-cap point. On their actual open tube they equal the earlier smooth
inverse, so derivatives retain the original open-subtype chain rule. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAmbientMetricCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeBoundaryGerm SourceActualCapNativeChartReadout
open SourceActualCapFilledMetricCoordinates SourceCapHalfspaceModel
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph
open SourceCapSmoothChartReadback SourceOpenRestrictionCalculus

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capAmbientPositiveCoordinates (p : CapSurface x) (z : CapFilledCarrier x d n) :
    CapSurface x × E2 :=
  capFullParameterInclusion x d p
    ((capFullModelChart x d p).symm (capFilledAxisChart x d n hn p z))

theorem capAmbientPositiveCoordinates_value (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    capAmbientPositiveCoordinates x d n hn p y.val = capFilledPositiveCoordinates x d n hn p y := by
  unfold capAmbientPositiveCoordinates capFilledPositiveCoordinates
  rw [capFilledSmoothTube_inverse_actual]

theorem capAmbientPositiveCoordinates_smoothOn (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn (𝓡∂ 4) NativeCapProductModel ∞
      (capAmbientPositiveCoordinates x d n hn p) (capFilledSmoothTubeImage x d n hn p) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply smoothOn_of_open_restrict (𝓡∂ 4) NativeCapProductModel
    (capFilledSmoothTubeImage x d n hn p)
  exact (capFilledPositiveCoordinates_smooth x d n hn p).congr
    (fun y => capAmbientPositiveCoordinates_value x d n hn p y)

def capAmbientCollarCoordinates (p : CapSurface x) (z : CapFilledCarrier x d n) :
    CollarNormalSource x d :=
  capNativeCollarChart x d (capAmbientPositiveCoordinates x d n hn p z)

theorem capAmbientCollarCoordinates_value (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    capAmbientCollarCoordinates x d n hn p y.val = capFilledCollarCoordinates x d n hn p y :=
  congrArg (capNativeCollarChart x d) (capAmbientPositiveCoordinates_value x d n hn p y)

theorem capAmbientCollarCoordinates_smoothAt (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : (capFilledPositiveCoordinates x d n hn p y).1 ∈ capIntrinsicCollarRegion x d) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (𝓡∂ 4) CollarNormalModel ∞ (capAmbientCollarCoordinates x d n hn p) y.val := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hp := (capAmbientPositiveCoordinates_smoothOn x d n hn p y.val y.property).contMDiffAt
    ((capFilledSmoothTubeImage x d n hn p).isOpen.mem_nhds y.property)
  have hbase : (capAmbientPositiveCoordinates x d n hn p y.val).1 ∈ capIntrinsicCollarRegion x d := by
    rw [capAmbientPositiveCoordinates_value]
    exact hy
  exact (capNativeCollarChart_smoothAt x d _ hbase).comp y.val hp

theorem capFilledTubeInclusion_derivative_surjective (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    letI := capFilledChartedSpace x d n hn
    Surjective (mfderiv (𝓡∂ 4) (𝓡∂ 4)
      (Subtype.val : capFilledSmoothTubeImage x d n hn p → CapFilledCarrier x d n) y) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (open_inclusion_derivative_bijective (𝓡∂ 4)
    (capFilledSmoothTubeImage x d n hn p) y).2

theorem capAmbientCollarCoordinates_derivative_injective (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : (capFilledPositiveCoordinates x d n hn p y).1 ∈ capIntrinsicCollarRegion x d) :
    letI := capFilledChartedSpace x d n hn
    Injective (mfderiv (𝓡∂ 4) CollarNormalModel (capAmbientCollarCoordinates x d n hn p) y.val) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact open_restrict_derivative_injective (𝓡∂ 4) CollarNormalModel
    (capFilledSmoothTubeImage x d n hn p)
    (capAmbientCollarCoordinates x d n hn p) (capFilledCollarCoordinates x d n hn p)
    (fun a => (capAmbientCollarCoordinates_value x d n hn p a).symm) y
    ((capAmbientCollarCoordinates_smoothAt x d n hn p y hy).mdifferentiableAt (by simp))
    (capFilledCollarCoordinates_derivative_injective x d n hn p y hy)

#print axioms capAmbientPositiveCoordinates_smoothOn
#print axioms capAmbientCollarCoordinates_derivative_injective
end KnotHolonomy.ContractRevision20261109.SourceCapAmbientMetricCoordinates
