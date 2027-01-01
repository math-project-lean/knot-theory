import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativeSmoothFlow
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Zero normal coordinate in ANY actual native chart target reads back as
the original boundary, not only in the point's preferred chart. -/
theorem actualChart_normal_zero_boundary (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ z : EuclideanSpace ℝ (Fin 4), z ∈ (extChartAt I p).target → z.ofLp 0 = 0 →
      (extChartAt I p).symm z ∈ actualBoundary x d n hn := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro z hz hz0
  have hfr : z ∈ frontier (range I) := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact hz0.symm
  have hsub : (extChartAt I p).target ⊆ range I := by
    intro y hy
    exact ⟨⟨y,hy.1⟩,rfl⟩
  have hft : z ∈ frontier (extChartAt I p).target := by
    change z ∈ closure (extChartAt I p).target ∧ z ∉ interior (extChartAt I p).target
    change z ∈ closure (range I) ∧ z ∉ interior (range I) at hfr
    exact ⟨subset_closure hz,fun hi => hfr.2 (interior_mono hsub hi)⟩
  have hs : (extChartAt I p).symm z ∈ (chartAt (EuclideanHalfSpace 4) p).source :=
    (chartAt (EuclideanHalfSpace 4) p).symm.map_source hz.2
  apply (actualBoundary_model_readback x d n hn _).mpr
  apply (ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (I := I) (n := ∞)
    (by simp) (chart_mem_atlas (EuclideanHalfSpace 4) p) hs).mpr
  change (extChartAt I p) ((extChartAt I p).symm z) ∈ frontier (extChartAt I p).target
  rw [(extChartAt I p).right_inv hz]
  exact hft

#print axioms actualChart_normal_zero_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
