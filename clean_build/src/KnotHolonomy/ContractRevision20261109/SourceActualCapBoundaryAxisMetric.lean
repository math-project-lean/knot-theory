import KnotHolonomy.ContractRevision20261109.SourceActualCapFilledBoundaryMetric

/-! The new full native metric is supplied at every literal boundary-axis
point of the SAME filled cap. The point is the original branch inclusion,
with the unchanged SOURCE knot parameter. All local membership and depth
conditions are proved internally, including the time-zero boundary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryAxisMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapBoundaryTube SourceActualCapBoundaryNormal
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeBoundaryGerm SourceSphereBoundaryDifferential
open SourceActualCapNativeRootMetric SourceActualCapContractibleCharts
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph
open SourceActualCapLocalNativeTube SourceActualCapFilledMetricCoordinates
open SourceActualCapFilledNativeMetric SourceActualCapFilledBoundaryMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capBoundaryAxisBase (k : Circle) : CapSurface x :=
  capCollarParameter x d (collarZero x d k)

theorem capBoundaryAxisBase_actual (k : Circle) :
    capBoundaryAxisBase x d k = sourceCapBoundaryMap x d k :=
  capCollarParameter_zero x d k

def capBoundaryAxisParameter (k : Circle) : CapSmoothFullDomain x d (capBoundaryAxisBase x d k) :=
  (⟨capBoundaryAxisBase x d k,capContractibleChart_self x d _⟩,
    ⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)

def capBoundaryAxisPoint (k : Circle) :
    capFilledSmoothTubeImage x d n hn (capBoundaryAxisBase x d k) :=
  capFilledSmoothTubeHomeomorph x d n hn _ (capBoundaryAxisParameter x d k)

theorem capBoundaryAxisPoint_actual (k : Circle) :
    (capBoundaryAxisPoint x d n hn k).val =
      capBranchInclusion x d n (sourceCapBoundaryMap x d k) := by
  change capFullChartMap x d n _ (capBoundaryAxisParameter x d k) = _
  have h : capFullChartMap x d n (capBoundaryAxisBase x d k) (capBoundaryAxisParameter x d k) =
      capBranchInclusion x d n (capBoundaryAxisBase x d k) :=
    capFullChartMap_axis x d n _ ⟨capBoundaryAxisBase x d k,capContractibleChart_self x d _⟩
  exact h.trans (congrArg (capBranchInclusion x d n) (capBoundaryAxisBase_actual x d k))

theorem capBoundaryAxisPoint_positive_coordinates (k : Circle) :
    capFilledPositiveCoordinates x d n hn (capBoundaryAxisBase x d k)
      (capBoundaryAxisPoint x d n hn k) = (capBoundaryAxisBase x d k,0) :=
  capFilledPositiveCoordinates_actual x d n hn _ (capBoundaryAxisParameter x d k)

theorem capBoundaryAxisPoint_collar_coordinates (k : Circle) :
    capFilledCollarCoordinates x d n hn (capBoundaryAxisBase x d k)
      (capBoundaryAxisPoint x d n hn k) = (collarZero x d k,0) := by
  unfold capFilledCollarCoordinates
  rw [capBoundaryAxisPoint_positive_coordinates]
  change (capIntrinsicCollarInverse x d (capCollarParameter x d (collarZero x d k)),0) = _
  rw [capIntrinsicCollarInverse_left]

/-- No additional local metric, root, chart, or time-zero regularity input. -/
theorem exists_capBoundaryAxis_nativeMetric (k : Circle) :
    ∃ U : Set (CapCollarSource x d), IsOpen U ∧
      ∃ e : NativeCollarRoot x d,
      IsOpen (capFilledNativeWindow x d n hn (capBoundaryAxisBase x d k) U) ∧
      capBoundaryAxisPoint x d n hn k ∈ capFilledNativeWindow x d n hn (capBoundaryAxisBase x d k) U ∧
      CapFilledNativeMetricOn x d n hn (capBoundaryAxisBase x d k) e
        (capFilledNativeWindow x d n hn (capBoundaryAxisBase x d k) U) ∧
      ∀ y ∈ capFilledNativeWindow x d n hn (capBoundaryAxisBase x d k) U,
        (capBranchedProjection x d n y.val).val =
          capBoundaryTube x d (((capFilledCollarCoordinates x d n hn (capBoundaryAxisBase x d k) y).1.1,
            coverMap n (e (capFilledCollarCoordinates x d n hn (capBoundaryAxisBase x d k) y)).2),
            (capFilledCollarCoordinates x d n hn (capBoundaryAxisBase x d k) y).1.2.val) := by
  apply exists_capFilledNativeBoundaryMetric x d n hn _ (capBoundaryAxisPoint x d n hn k)
  · rw [capBoundaryAxisPoint_positive_coordinates]
    exact (capIntrinsicCollar x d).map_source (capCollarWidth_pos x d)
  · rw [capBoundaryAxisPoint_collar_coordinates]
    exact capNativeCollarWidth_pos x d

#print axioms capBoundaryAxisPoint_actual
#print axioms exists_capBoundaryAxis_nativeMetric
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryAxisMetric
