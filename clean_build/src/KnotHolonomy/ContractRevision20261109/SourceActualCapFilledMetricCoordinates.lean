import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeChartReadout

/-! Actual smooth coordinates on the previously constructed filled cap,
including its branch axis. These maps keep the literal full-chart map and
use the actual smooth inverse, rather than differentiating the branching
projection at its singular axis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapFilledMetricCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryNormal SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceActualCapNativeBoundaryGerm
open SourceActualCapNativeBoundaryProjection SourceActualCapNativeChartReadout
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph
open SourceActualCapLocalNativeTube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capFullParameterInclusion (p : CapSurface x) (a : CapSmoothFullDomain x d p) :
    CapSurface x × NormalE2 := (a.1.val,a.2.val)

theorem capFullParameterInclusion_smooth (p : CapSurface x) :
    ContMDiff NativeCapProductModel NativeCapProductModel ∞ (capFullParameterInclusion x d p) :=
  ((contMDiff_subtype_val (U := capSmoothSurfaceOpen x d p)).comp contMDiff_fst).prodMk
    ((contMDiff_subtype_val (U := capSmoothNormalDisk x d)).comp contMDiff_snd)

theorem capFullParameterInclusion_derivative_injective (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    Injective (mfderiv NativeCapProductModel NativeCapProductModel
      (capFullParameterInclusion x d p) a) := by
  have hb := (contMDiff_subtype_val (I := boundaryModel)
    (U := capSmoothSurfaceOpen x d p) (n := ∞) a.1).mdifferentiableAt (by simp)
  have hn := (contMDiff_subtype_val (I := 𝓘(ℝ,NormalE2))
    (U := capSmoothNormalDisk x d) (n := ∞) a.2).mdifferentiableAt (by simp)
  have hib := (Manifold.IsSmoothEmbedding.of_opens (I := boundaryModel) (n := ∞)
    (capSmoothSurfaceOpen x d p)).isImmersion.mfderiv_injective (by simp) a.1
  have hin := (Manifold.IsSmoothEmbedding.of_opens (I := 𝓘(ℝ,NormalE2)) (n := ∞)
    (capSmoothNormalDisk x d)).isImmersion.mfderiv_injective (by simp) a.2
  change Injective (mfderiv NativeCapProductModel NativeCapProductModel
    (Prod.map (Subtype.val : capSmoothSurfaceOpen x d p → CapSurface x)
      (Subtype.val : capSmoothNormalDisk x d → NormalE2)) a)
  rw [mfderiv_prodMap hb hn]
  intro u v huv
  have hb' := congrArg (fun z : TangentSpace NativeCapProductModel (capFullParameterInclusion x d p a) => z.1) huv
  have hn' := congrArg (fun z : TangentSpace NativeCapProductModel (capFullParameterInclusion x d p a) => z.2) huv
  exact Prod.ext (hib hb') (hin hn')

variable (n : ℕ) (hn : 0 < n)

def capFilledPositiveCoordinates (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) : CapSurface x × NormalE2 :=
  capFullParameterInclusion x d p ((capFilledSmoothTubeHomeomorph x d n hn p).symm y)

theorem capFilledPositiveCoordinates_smooth (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) NativeCapProductModel ∞ (capFilledPositiveCoordinates x d n hn p) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (capFullParameterInclusion_smooth x d p).comp
    (capFilledSmoothTube_inverse_smooth x d n hn p)

theorem capFilledPositiveCoordinates_derivative_injective (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    letI := capFilledChartedSpace x d n hn
    Injective (mfderiv (𝓡∂ 4) NativeCapProductModel (capFilledPositiveCoordinates x d n hn p) y) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let e := (capFilledTubeDiffeomorph x d n hn p).symm
  have he : capFilledPositiveCoordinates x d n hn p = capFullParameterInclusion x d p ∘ e := rfl
  rw [he,mfderiv_comp y
    ((capFullParameterInclusion_smooth x d p (e y)).mdifferentiableAt (by simp))
    ((e.contMDiff y).mdifferentiableAt (by simp))]
  exact (capFullParameterInclusion_derivative_injective x d p (e y)).comp
    (e.isInvertible_mfderiv (by simp)).injective

theorem capFilledPositiveCoordinates_actual (p : CapSurface x) (a : CapSmoothFullDomain x d p) :
    capFilledPositiveCoordinates x d n hn p (capFilledSmoothTubeHomeomorph x d n hn p a) =
      (a.1.val,a.2.val) := by
  unfold capFilledPositiveCoordinates
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem capFilledPositiveCoordinates_projection (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : (capFilledPositiveCoordinates x d n hn p y).1 ∈ capIntrinsicCollarRegion x d) :
    (capBranchedProjection x d n y.val).val =
      capPositiveNativeProjection x d n
        (capIntrinsicCollarInverse x d (capFilledPositiveCoordinates x d n hn p y).1)
        (capFilledPositiveCoordinates x d n hn p y).2 := by
  let a := (capFilledSmoothTubeHomeomorph x d n hn p).symm y
  have ha : capFullChartMap x d n p a = y.val :=
    congrArg Subtype.val ((capFilledSmoothTubeHomeomorph x d n hn p).apply_symm_apply y)
  rw [←ha]
  exact capFilledChart_collar_projection x d n p a hy

def capFilledCollarCoordinates (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) : CollarNormalSource x d :=
  capNativeCollarChart x d (capFilledPositiveCoordinates x d n hn p y)

theorem capFilledCollarCoordinates_smoothAt (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : (capFilledPositiveCoordinates x d n hn p y).1 ∈ capIntrinsicCollarRegion x d) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (𝓡∂ 4) CollarNormalModel ∞ (capFilledCollarCoordinates x d n hn p) y := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (capNativeCollarChart_smoothAt x d _ hy).comp y
    (capFilledPositiveCoordinates_smooth x d n hn p y)

theorem capFilledCollarCoordinates_derivative_injective (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : (capFilledPositiveCoordinates x d n hn p y).1 ∈ capIntrinsicCollarRegion x d) :
    letI := capFilledChartedSpace x d n hn
    Injective (mfderiv (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d n hn p) y) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  change Injective (mfderiv (𝓡∂ 4) CollarNormalModel
    (capNativeCollarChart x d ∘ capFilledPositiveCoordinates x d n hn p) y)
  rw [mfderiv_comp y ((capNativeCollarChart_smoothAt x d _ hy).mdifferentiableAt (by simp))
    ((capFilledPositiveCoordinates_smooth x d n hn p y).mdifferentiableAt (by simp))]
  exact (capNativeCollarChart_derivative_injective x d _ hy).comp
    (capFilledPositiveCoordinates_derivative_injective x d n hn p y)

theorem capFilledCollarCoordinates_projection (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p)
    (hy : (capFilledPositiveCoordinates x d n hn p y).1 ∈ capIntrinsicCollarRegion x d) :
    (capBranchedProjection x d n y.val).val =
      capPositiveNativeProjection x d n (capFilledCollarCoordinates x d n hn p y).1
        (capFilledCollarCoordinates x d n hn p y).2 :=
  capFilledPositiveCoordinates_projection x d n hn p y hy

#print axioms capFilledPositiveCoordinates_derivative_injective
#print axioms capFilledPositiveCoordinates_projection
#print axioms capFilledCollarCoordinates_derivative_injective
end KnotHolonomy.ContractRevision20261109.SourceActualCapFilledMetricCoordinates
