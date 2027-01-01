import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ProjectedInteriorMargin

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SourceCapFilledChartedSpace GC01

variable (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
variable (n : ℕ) (hn : 0<n)

/-- Any point of the same actual interior has an original extended chart
with a positive Euclidean closed-ball buffer entirely inside its interior
target. No smooth chart across the cap boundary is used. -/
theorem actualInterior_extChart_ball (p : ActualCapInterior x d n hn) :
    letI := capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let e := extChartAt IC p.val
    ∃ r : ℝ, 0 < r ∧ closedBall (e p.val) r ⊆ e.target ∧
      ∀ z ∈ closedBall (e p.val) r, e.symm z ∉ actualBoundary x d n hn := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  let e := extChartAt IC p.val
  dsimp only
  have hpO : p.val ∈ (capInteriorOpen x d n hn : Set (CapFilledCarrier x d n)) := by
    have hp := p.property
    simpa only [actualBoundary,compl_compl] using hp
  have hpi : IC.IsInteriorPoint p.val := (capInteriorOpen_mem x d n hn p.val).mp hpO
  have hpT : e p.val ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.mp hpi
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hpT)
  have hclose : closedBall (e p.val) (r/2) ⊆ interior e.target :=
    (closedBall_subset_ball (half_lt_self hr)).trans hsub
  refine ⟨r/2,half_pos hr,hclose.trans interior_subset,?_⟩
  intro z hz
  have hzT := interior_subset (hclose hz)
  have hzs : e.symm z ∈ (chartAt (EuclideanHalfSpace 4) p.val).source := by
    rw [←extChartAt_source IC]
    exact e.map_target hzT
  have hi : IC.IsInteriorPoint (e.symm z) := by
    apply (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas
      («I» := IC) (n := ∞) (by simp) (chart_mem_atlas _ _) hzs).mpr
    change e (e.symm z) ∈ interior e.target
    rw [e.right_inv hzT]
    exact hclose hz
  exact fun hb => hb ((capInteriorOpen_mem x d n hn (e.symm z)).mpr hi)

#print axioms actualInterior_extChart_ball
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
