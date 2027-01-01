import P015OutgoingRootPath
import P015BoundaryFactorization

set_option maxHeartbeats 8000000

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapNormalCharts SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph
open SourceCapFilledTubeDiffeomorph SourceActualCapNativeChartReadout
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Dots.SharedGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem outgoingBoundary_cap_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun y : OutgoingBoundary x d n => y.val.1) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  letI := GC01.actualBoundaryChartedSpace x d n hn
  have h := (GC01.actualBoundary_inclusion_smooth x d n hn).comp
    (outgoingBoundaryHomeomorph_symm_smooth x d n hn)
  simpa only [Function.comp_def, outgoingBoundaryHomeomorph,
    GG40OriginalCollar.gc01ActualBoundaryOriginalGG25Homeomorph_symm_cap] using h

def outgoingBoundaryTubePoint (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (y : OutgoingBoundary x d n) : capFilledSmoothTubeImage x d n hn p := by
  classical
  exact if h : y.val.1 ∈ capFilledSmoothTubeImage x d n hn p then ⟨y.val.1,h⟩
    else capFilledTubeDiffeomorph x d n hn p a₀

theorem outgoingBoundaryTubePoint_value (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (y : OutgoingBoundary x d n) (hy : y.val.1 ∈ capFilledSmoothTubeImage x d n hn p) :
    (outgoingBoundaryTubePoint x d n hn p a₀ y).val = y.val.1 := by
  classical
  simp only [outgoingBoundaryTubePoint,hy,dif_pos]

theorem outgoingBoundaryTubePoint_smoothAt (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (y : OutgoingBoundary x d n) (hy : y.val.1 ∈ capFilledSmoothTubeImage x d n hn p) :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingBoundaryTubePoint x d n hn p a₀) y := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  have hc := outgoingBoundary_cap_smooth x d n hn y
  have he : ∀ᶠ z in 𝓝 y, z.val.1 ∈ capFilledSmoothTubeImage x d n hn p :=
    hc.continuousAt.preimage_mem_nhds ((capFilledSmoothTubeImage x d n hn p).isOpen.mem_nhds hy)
  apply (ContMDiffAt.subtypeVal_comp_iff (capFilledSmoothTubeImage x d n hn p) _ y).mp
  exact hc.congr_of_eventuallyEq (he.mono (fun z hz =>
    outgoingBoundaryTubePoint_value x d n hn p a₀ z hz))

/-- Read the literal full original boundary in the original native cap tube
diffeomorphism. The fallback is outside its stated source only. -/
def outgoingBoundaryNativeCoordinates (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (y : OutgoingBoundary x d n) : CapSmoothFullDomain x d p := by
  letI := capFilledChartedSpace x d n hn
  exact (capFilledTubeDiffeomorph x d n hn p).symm (outgoingBoundaryTubePoint x d n hn p a₀ y)

theorem outgoingBoundaryNativeCoordinates_value (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (y : OutgoingBoundary x d n) (hy : y.val.1 ∈ capFilledSmoothTubeImage x d n hn p) :
    capFullChartMap x d n p (outgoingBoundaryNativeCoordinates x d n hn p a₀ y) = y.val.1 := by
  letI := capFilledChartedSpace x d n hn
  rw [← capFilledTubeDiffeomorph_actual x d n hn p]
  unfold outgoingBoundaryNativeCoordinates
  rw [Diffeomorph.apply_symm_apply]
  exact outgoingBoundaryTubePoint_value x d n hn p a₀ y hy

theorem outgoingBoundaryNativeCoordinates_smoothAt (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (y : OutgoingBoundary x d n) (hy : y.val.1 ∈ capFilledSmoothTubeImage x d n hn p) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiffAt (modelWithCornersSelf ℝ (Fin 3 → ℝ)) SourceCapHalfspaceModel.NativeCapProductModel ∞
      (outgoingBoundaryNativeCoordinates x d n hn p a₀) y := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  exact (capFilledTubeDiffeomorph x d n hn p).contMDiff_invFun.contMDiffAt.comp y
    (outgoingBoundaryTubePoint_smoothAt x d n hn p a₀ y hy)

def outgoingBoundaryCollarCoordinates (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (y : OutgoingBoundary x d n) : CollarNormalSource x d :=
  let a := outgoingBoundaryNativeCoordinates x d n hn p a₀ y
  capNativeCollarChart x d (a.1.val,a.2.val)

theorem outgoingBoundaryCollarCoordinates_smoothAt (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (y : OutgoingBoundary x d n) (hy : y.val.1 ∈ capFilledSmoothTubeImage x d n hn p)
    (ha : (outgoingBoundaryNativeCoordinates x d n hn p a₀ y).1.val ∈ capIntrinsicCollarRegion x d) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiffAt (modelWithCornersSelf ℝ (Fin 3 → ℝ)) CollarNormalModel ∞
      (outgoingBoundaryCollarCoordinates x d n hn p a₀) y := by
  letI := outgoingBoundaryChartedSpace x d n hn
  have h := outgoingBoundaryNativeCoordinates_smoothAt x d n hn p a₀ y hy
  have h₁ := (contMDiff_subtype_val (I := KnotHolonomy.Geometry.SurfaceLocalGeometry.boundaryModel)).contMDiffAt.comp y h.fst
  have h₂ := (contMDiff_subtype_val (I := modelWithCornersSelf ℝ E2)).contMDiffAt.comp y h.snd
  exact (capNativeCollarChart_smoothAt x d _ ha).comp y (h₁.prodMk h₂)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
