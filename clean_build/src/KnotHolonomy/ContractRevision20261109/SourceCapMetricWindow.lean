import KnotHolonomy.ContractRevision20261109.SourceCapBoundaryRootData
import KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSpherePhysical

/-! The actual coupled root gives its own full metric window, and the
literal punctured part lies in the chart-independent sphere collar.
Every property uses that same root; no witnesses are silently identified. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapMetricWindow
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Family.KnotTubularNeighborhood
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar SourceActualCapNativeBoundaryGerm
open SourceActualCapBoundaryNormalTrivialization SourceActualCapBoundaryNormal
open SourceActualCapBoundaryTube SourceActualCapSphereCoordinates SourceActualCapSphereCollar
open SourceActualCapFilledMetricCoordinates SourceActualCapFilledNativeMetric
open SourceActualCapFilledPhysicalMetric SourceActualCapFilledBoundaryMetric
open SourceActualCapMatchedBoundaryMetric SourceActualCapBoundaryAxisMetric
open SourceActualCapNativeRootMetric SourceActualCapRootPhysicalMetric
open SourceCapBoundaryRootData SourceCapBranchedCarrier SourceCapFilledTubeDiffeomorph
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedSpherePhysical
open SourceActualCapLocalNativeTube SourceCapLocalNativeLift

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev capRootMetricWindow (p : CapSurface x) (R : CapMetricRootData x d n) :=
  capMatchedMetricWindow x d n hn p R.baseSet

theorem capRootMetricWindow_open (p : CapSurface x) (R : CapMetricRootData x d n) :
    IsOpen (capRootMetricWindow x d n hn p R) :=
  capMatchedMetricWindow_isOpen x d n hn p R.baseSet R.baseSet_open

theorem capRootMetricWindow_norm (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capFilledSmoothTubeImage x d n hn p) (hy : y ∈ capRootMetricWindow x d n hn p R) :
    ‖(R.root (capFilledCollarCoordinates x d n hn p y)).2‖ =
      ‖(capFilledCollarCoordinates x d n hn p y).2‖ :=
  R.norm_eq _ hy.1.2 _

theorem capRootMetricWindow_projection (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capFilledSmoothTubeImage x d n hn p) (hy : y ∈ capRootMetricWindow x d n hn p R) :
    (capBranchedProjection x d n y.val).val = capBoundaryTube x d
      (((capFilledCollarCoordinates x d n hn p y).1.1,
        coverMap n (R.root (capFilledCollarCoordinates x d n hn p y)).2),
        (capFilledCollarCoordinates x d n hn p y).1.2.val) :=
  (capFilledCollarCoordinates_projection x d n hn p y hy.1.1).trans
    (R.projection_eq _ hy.1.2 _)

theorem capRootMetricWindow_boundaryTube_source (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capFilledSmoothTubeImage x d n hn p) (hy : y ∈ capRootMetricWindow x d n hn p R) :
    (((capFilledCollarCoordinates x d n hn p y).1.1,
        coverMap n (R.root (capFilledCollarCoordinates x d n hn p y)).2),
        (capFilledCollarCoordinates x d n hn p y).1.2.val) ∈ (capBoundaryTube x d).source := by
  apply (capBoundaryTube_source_iff x d _).mpr
  constructor
  · rw [coverMap_norm,capRootMetricWindow_norm x d n hn p R y hy]
    exact hy.2.trans (capMatchedMetricRadius_lt_tube x d)
  · exact ⟨(neg_neg_of_pos (actualCapSphereFlowData x d).width_pos).trans_le
      (capFilledCollarCoordinates x d n hn p y).1.2.property.1,
      (R.depth hy.1.2).trans ((capNativeCollarWidth_lt x d).trans (capCollarWidth_lt_flowWidth x d))⟩

theorem capRootMetricWindow_physical_iff (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capFilledSmoothTubeImage x d n hn p) (hy : y ∈ capRootMetricWindow x d n hn p R) :
    y ∈ capFilledPhysicalRegion x d n hn p R.root ↔
      (capFilledCollarCoordinates x d n hn p y).2 ≠ 0 := by
  constructor
  · intro hphys hz
    have hnz : (R.root (capFilledCollarCoordinates x d n hn p y)).2 ≠ 0 := hphys.2.2.2
    have he := capRootMetricWindow_norm x d n hn p R y hy
    rw [hz,norm_zero] at he
    exact hnz (norm_eq_zero.mp he)
  · intro hz
    refine ⟨hy.1.1,R.source_on ⟨hy.1.2,mem_univ _⟩,?_,?_⟩
    · change ‖(R.root (capFilledCollarCoordinates x d n hn p y)).2‖ < tubeRadius d.representative
      rw [capRootMetricWindow_norm x d n hn p R y hy]
      exact hy.2.trans (capMatchedMetricRadius_lt_tube x d)
    · intro hezero
      have he := capRootMetricWindow_norm x d n hn p R y hy
      rw [hezero,norm_zero] at he
      exact hz (norm_eq_zero.mp he.symm)

theorem capFilledCollarCoordinates_cover_iff (p : CapSurface x)
    (y : capFilledSmoothTubeImage x d n hn p) :
    y.val ∈ range (capCoverInclusion x d n) ↔
      (capFilledCollarCoordinates x d n hn p y).2 ≠ 0 := by
  let a := (capFilledSmoothTubeHomeomorph x d n hn p).symm y
  have ha : capFullChartMap x d n p a = y.val :=
    congrArg Subtype.val ((capFilledSmoothTubeHomeomorph x d n hn p).apply_symm_apply y)
  change y.val ∈ range (capCoverInclusion x d n) ↔ a.2.val ≠ 0
  constructor
  · rintro ⟨e,he⟩ hz
    have hb : capFullChartMap x d n p a = capBranchInclusion x d n a.1.val := by
      unfold capFullChartMap
      rw [dif_pos hz]
    exact capCoverInclusion_ne_branch x d n e a.1.val (he.trans (ha.symm.trans hb))
  · intro hz
    refine ⟨capLocalNativeLift x d n p
      (a.1,⟨a.2.val,hz,by
        have hmem : a.2.val ∈ ball (0 : E2) (capLocalNativeRadius x d) := a.2.property
        simpa only [mem_ball,dist_zero_right] using hmem⟩),?_⟩
    change capCoverInclusion x d n _ = y.val
    unfold capFullChartMap at ha
    rw [dif_neg hz] at ha
    exact ha

theorem capRootMetricWindow_mem_global (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capFilledPhysicalOpen x d n hn p R.root)
    (hy : y.val ∈ capRootMetricWindow x d n hn p R) :
    y.val.val ∈ capPuncturedSphereOpen x d n := by
  refine ⟨(capFilledCollarCoordinates_cover_iff x d n hn p y.val).mpr
    ((capRootMetricWindow_physical_iff x d n hn p R y.val hy).mp y.property),?_⟩
  change (capBranchedProjection x d n y.val.val).val ∈ (capSphereCollar x d).target
  rw [capRootMetricWindow_projection x d n hn p R y.val hy]
  exact (capSphereCollar x d).map_source
    (capRootMetricWindow_boundaryTube_source x d n hn p R y.val hy).2

theorem capRootMetricWindow_metric (p : CapSurface x) (R : CapMetricRootData x d n) :
    CapFilledNativeMetricOn x d n hn p R.root (capRootMetricWindow x d n hn p R) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  refine ⟨fun y _ u v => capFilledNativeTensor_symmetric x d n hn p R.root y u v,?_,?_⟩
  · intro y hy u hu
    exact capFilledNativeTensor_positive x d n hn p R.root y
      ⟨hy.1.1,R.source_on ⟨hy.1.2,mem_univ _⟩⟩
      (capMetricRoot_depth x d n R _ hy.1.2) u hu
  · exact (capFilledNativeTensor_quadratic_smooth x d n hn p R.root).mono
      (fun z hz => ⟨hz.1.1,R.source_on ⟨hz.1.2,mem_univ _⟩⟩)

#print axioms capRootMetricWindow_mem_global
#print axioms capRootMetricWindow_metric
end KnotHolonomy.ContractRevision20261109.SourceCapMetricWindow
