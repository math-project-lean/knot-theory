import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualBranchMouth
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Metric CategoryTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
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

theorem actualBranchMouth_mem_interior (p : ActualInteriorMouthSource x d) :
    actualBranchMouth x d n p.val ∉ actualBoundary x d n hn := by
  letI := capFilledChartedSpace x d n hn
  let c := capBranchInclusion x d n p.val
  change c ∈ (actualBoundary x d n hn)ᶜ
  have hs : c ∈ (chartAt (EuclideanHalfSpace 4) c).source := mem_chart_source _ _
  apply (actualChart_interior_iff_normal_positive x d n hn c c hs).mpr
  have hi : boundaryModel.IsInteriorPoint p.val := ((sourceCap x d).norm_lt_one_iff p.val).mp p.property
  have hs₂ : p.val ∈ (capSurfaceChart x d p.val).source := capSurfaceChart_source x d p.val
  have hzero : ((capSurfaceChart x d p.val).extend boundaryModel p.val).ofLp 0 ≠ 0 := by
    intro h
    have hb := (maximalChart_boundary_iff _ (capSurfaceChart_maximal x d p.val) hs₂).mpr h
    exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).mp hb) hi
  have hpos : 0 < (boundaryModel (capSurfaceChart x d p.val p.val)).ofLp 0 := by
    apply lt_of_le_of_ne (capSurfaceChart x d p.val p.val).property
    exact fun h => hzero h.symm
  let u := capContractibleChartPoint x d p.val
  let a : CapFullChartDomain x d p.val := (u,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)
  have ha : capFullChartMap x d n p.val a = c := capFullChartMap_axis x d n p.val u
  change 0 < ((modelWithCornersEuclideanHalfSpace 4)
    (capFilledAxisChart x d n hn p.val c)).ofLp 0
  rw [← ha,capFilledAxisChart_actual]
  change 0 < ((modelWithCornersEuclideanHalfSpace 4)
    (nativeCapHalfspaceHomeomorph (capContractibleModelMap x d p.val a.1,a.2.val))).ofLp 0
  rw [nativeCapHalfspace_model,nativeCapModelCoordinates_first]
  exact hpos

/-- Exact cap-interior subtype target; the value forgets to the literal
current branch inclusion and carries no new SOURCE hypothesis. -/
def actualInteriorBranchMouth :
    C(ActualInteriorMouthSource x d,ActualCapInterior x d n hn) :=
  interiorEndpoint ((actualBranchMouth x d n).comp (⟨Subtype.val,continuous_subtype_val⟩ :
    C(ActualInteriorMouthSource x d,CapSurface x))) (actualBranchMouth_mem_interior x d n hn)

theorem actualInteriorBranchMouth_value (p : ActualInteriorMouthSource x d) :
    (actualInteriorBranchMouth x d n hn p).val = capBranchInclusion x d n p.val := rfl

#print axioms actualInteriorBranchMouth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
