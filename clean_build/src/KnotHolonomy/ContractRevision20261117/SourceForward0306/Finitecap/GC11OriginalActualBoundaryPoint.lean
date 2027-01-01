import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualBranchMouth
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Metric CategoryTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapFilledChartedSpace SourceCapHalfspaceModel
open KnotHolonomy.Geometry.SurfaceLocalGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The strictly interior part of the original cap surface, read directly
from the original physical cap map. -/
def ActualInteriorMouthSource : Set (CapSurface x) :=
  {p | ‖(sourceCap x d).map p‖ < 1}


/-- The filled cap has a boundary point without asking the caller for one:
take the native branch over the actual oriented Seifert boundary at angle 1. -/
def originalBoundaryAxisPoint : actualBoundary x d n hn := by
  letI := capFilledChartedSpace x d n hn
  let p := (sourceCapSurface x).boundary.map (1 : Circle)
  let c := capBranchInclusion x d n p
  refine ⟨c,?_⟩
  by_contra h
  have hs : c ∈ (chartAt (EuclideanHalfSpace 4) c).source := mem_chart_source _ _
  have hp := (actualChart_interior_iff_normal_positive x d n hn c c hs).mp h
  have hb : boundaryModel.IsBoundaryPoint p := by
    change p ∈ boundaryModel.boundary _
    rw [← (sourceCapSurface x).boundary.wholeBoundary]; exact mem_range_self _
  have hzero := (maximalChart_boundary_iff _ (capSurfaceChart_maximal x d p) (capSurfaceChart_source x d p)).mp hb
  let u := capContractibleChartPoint x d p
  let a : CapFullChartDomain x d p := (u,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)
  have ha : capFullChartMap x d n p a = c := capFullChartMap_axis x d n p u
  change 0 < ((modelWithCornersEuclideanHalfSpace 4) (capFilledAxisChart x d n hn p c)).ofLp 0 at hp
  rw [← ha,capFilledAxisChart_actual] at hp
  change 0 < ((modelWithCornersEuclideanHalfSpace 4) (nativeCapHalfspaceHomeomorph (capContractibleModelMap x d p a.1,a.2.val))).ofLp 0 at hp
  rw [nativeCapHalfspace_model,nativeCapModelCoordinates_first] at hp
  change 0 < ((capSurfaceChart x d p).extend boundaryModel p).ofLp 0 at hp
  exact (ne_of_gt hp) hzero
theorem originalBoundaryAxisPoint_value :
    (originalBoundaryAxisPoint x d n hn).val = capBranchInclusion x d n ((sourceCapSurface x).boundary.map (1 : Circle)) := rfl
#print axioms originalBoundaryAxisPoint
#print axioms originalBoundaryAxisPoint_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
