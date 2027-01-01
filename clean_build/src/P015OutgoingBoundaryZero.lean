import P015OutgoingBoundaryNative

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
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube SourceActualCapSphereCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Family.KnotTubularNeighborhood

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

/-- The original physical sphere condition forces the original intrinsic cap
clock to be literally zero in the same native root window. -/
theorem outgoingNativeBoundary_time_zero (R : CapMetricRootData x d n)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (y : OutgoingBoundary x d n)
    (ha : capFullChartMap x d n p a = y.val.1)
    (hareg : a.1.val ∈ capIntrinsicCollarRegion x d)
    (hR : capIntrinsicCollarInverse x d a.1.val ∈ R.baseSet)
    (hnorm : ‖a.2.val‖ < tubeRadius d.representative) :
    (capIntrinsicCollarInverse x d a.1.val).2.val = 0 := by
  let w : CollarNormalSource x d := (capIntrinsicCollarInverse x d a.1.val,a.2.val)
  let q : BoundaryTubeSource := ((w.1.1,coverMap n (R.root w).2),w.1.2.val)
  have ht : w.1.2.val < capFlowWidth x d :=
    (R.depth hR).trans ((capNativeCollarWidth_lt x d).trans (capCollarWidth_lt_flowWidth x d))
  have hflow : 0 < capFlowWidth x d := (capCollarWidth_pos x d).trans (capCollarWidth_lt_flowWidth x d)
  have hsource : q ∈ (capBoundaryTube x d).source := by
    apply (capBoundaryTube_source_iff x d q).2
    refine ⟨?_,?_,ht⟩
    · change ‖coverMap n (R.root w).2‖ < _
      rw [coverMap_norm,R.norm_eq w.1 hR w.2]
      exact hnorm
    · exact (neg_neg_of_pos hflow).trans_le w.1.2.property.1
  have hproj : (capBranchedProjection x d n (capFullChartMap x d n p a)).val = capBoundaryTube x d q := by
    rw [capFilledChart_collar_projection x d n p a hareg]
    exact R.projection_eq w.1 hR w.2
  have hsphere : capBoundaryTube x d q ∈ Metric.sphere 0 1 := by
    have hy : (capBranchedProjection x d n y.val.1).val = y.val.2.val := y.property
    rw [← hproj,ha,hy]
    exact y.val.2.property
  exact (capBoundaryTube_sphere_iff x d q hsource).1 hsphere

theorem outgoingAxisBase_boundary (p : CapSurface x) (y : OutgoingBoundary x d n)
    (haxis : capBranchInclusion x d n p = y.val.1) :
    KnotHolonomy.Geometry.SurfaceLocalGeometry.boundaryModel.IsBoundaryPoint p := by
  apply ((sourceCap x d).norm_eq_one_iff p).1
  have hp : (capBranchedProjection x d n y.val.1).val = y.val.2.val := y.property
  rw [← haxis,capBranchedProjection_axis] at hp
  rw [hp]
  exact (mem_sphere_zero_iff_norm).1 y.val.2.property

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
