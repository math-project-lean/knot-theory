import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualLocalCollarData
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

/-- The original boundary has zero normal coordinate in ANY original chart
containing it, not just the point's preferred chart. -/
theorem actualBoundary_normal_zero_in_chart (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p b : CapFilledCarrier x d n) (hb : b ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    b ∈ (chartAt (EuclideanHalfSpace 4) p).source →
      (extChartAt (modelWithCornersEuclideanHalfSpace 4) p b).ofLp 0 = 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  intro hsource
  have hnot := (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint b).mp
    ((actualBoundary_model_readback x d n hn b).mp hb)
  apply le_antisymm _ (e b).property
  by_contra h
  have hpos : 0 < (extChartAt I p b).ofLp 0 := lt_of_not_ge h
  apply hnot
  apply (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := I) (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 4) p) hsource).mpr
  have hes : b ∈ (e.extend I).source := by
    simpa only [OpenPartialHomeomorph.extend_source] using hsource
  have ht := (e.extend I).map_source hes
  rw [OpenPartialHomeomorph.extend_target] at ht ⊢
  rw [interior_inter,(e.open_target.preimage I.continuous_symm).interior_eq]
  refine ⟨ht.1,?_⟩
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hpos

def boundaryTimeEncode4 (z : EuclideanSpace ℝ (Fin 4)) (t : ℝ) := z + t • normalUnit4

theorem boundaryTimeEncode4_normal (z : EuclideanSpace ℝ (Fin 4)) (hz : z.ofLp 0 = 0) (t : ℝ) :
    (boundaryTimeEncode4 z t).ofLp 0 = t := by
  change z.ofLp 0 + t * 1 = t
  rw [hz,zero_add,mul_one]

theorem boundaryTimeEncode4_start (z : EuclideanSpace ℝ (Fin 4)) (hz : z.ofLp 0 = 0) (t : ℝ) :
    boundaryTimeEncode4 z t - normalProjection4 (boundaryTimeEncode4 z t) = z := by
  have hP : normalProjection4 (boundaryTimeEncode4 z t) = t • normalUnit4 := by
    change (boundaryTimeEncode4 z t).ofLp 0 • normalUnit4 = _
    rw [boundaryTimeEncode4_normal z hz t]
  rw [hP]
  exact add_sub_cancel_right z (t • normalUnit4)

theorem collarCoordinateFlow4_encode (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (K : NNReal) (hv : LipschitzWith K v) (z : EuclideanSpace ℝ (Fin 4))
    (hz : z.ofLp 0 = 0) (t : ℝ) :
    collarCoordinateFlow4 v hv (boundaryTimeEncode4 z t) = ODE.globalSolution v hv z t := by
  simp only [collarCoordinateFlow4,boundaryTimeEncode4_start z hz t,boundaryTimeEncode4_normal z hz t]

theorem boundaryTimeEncode4_injective
    (z w : EuclideanSpace ℝ (Fin 4)) (hz : z.ofLp 0 = 0) (hw : w.ofLp 0 = 0)
    (t s : ℝ) (h : boundaryTimeEncode4 z t = boundaryTimeEncode4 w s) : z = w ∧ t = s := by
  have ht : t = s := by
    have hh := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y.ofLp 0) h
    simpa only [boundaryTimeEncode4_normal z hz t,boundaryTimeEncode4_normal w hw s] using hh
  refine ⟨?_,ht⟩
  rw [ht] at h
  exact add_right_cancel h

#print axioms actualBoundary_normal_zero_in_chart
#print axioms collarCoordinateFlow4_encode
#print axioms boundaryTimeEncode4_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
