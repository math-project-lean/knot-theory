import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- In any original chart containing an interior point, its normal height is
strictly positive. This uses the same original atlas, not a replacement. -/
theorem actualBoundaryChartHeight_pos (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hp : p ∉ actualBoundary x d n hn)
    (hs : p ∈ actualBoundaryChartSource x d n hn i) :
    0 < actualBoundaryChartHeight x d n hn i p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) i.val.val
  have hb : ¬ I.IsBoundaryPoint p := fun h => hp ((actualBoundary_model_readback x d n hn p).mpr h)
  have hi : I.IsInteriorPoint p := by
    by_contra h
    exact hb ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint p).mpr h)
  have he := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 4) i.val.val) hs).mp hi
  have hsub : (e.extend I).target ⊆ Set.range I := by
    rw [OpenPartialHomeomorph.extend_target]
    exact Set.inter_subset_right
  have h := interior_mono hsub he
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
  exact h

def actualBoundaryWeightSum (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) : ℝ :=
  ∑ i : ActualBoundaryChartIndex x d n hn, (actualBoundaryPartition x d n hn i) p

def actualBoundaryPositiveWeightRegion (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) : Set (CapFilledCarrier x d n) :=
  {p | 0 < actualBoundaryWeightSum x d n hn p}

theorem actualBoundaryWeightSum_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (actualBoundaryWeightSum x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact ContMDiff.sum (fun i _ => (actualBoundaryPartition x d n hn i).contMDiff)

theorem actualBoundaryPositiveWeightRegion_open (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    IsOpen (actualBoundaryPositiveWeightRegion x d n hn) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact isOpen_lt continuous_const (actualBoundaryWeightSum_smooth x d n hn).continuous

theorem actualBoundary_subset_positiveWeightRegion (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    actualBoundary x d n hn ⊆ actualBoundaryPositiveWeightRegion x d n hn := by
  intro p hp
  have h := actualBoundaryPartition_sum x d n hn p hp
  rw [finsum_eq_sum_of_fintype] at h
  change 0 < actualBoundaryWeightSum x d n hn p
  change 0 < ∑ i : ActualBoundaryChartIndex x d n hn, (actualBoundaryPartition x d n hn i) p
  rw [h]
  norm_num

/-- Exact boundary zero locus on an actual open neighborhood of the original
boundary; no transversality or collar is assumed or claimed by this result. -/
theorem actualBoundaryDefiningCandidate_zero_iff (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundaryPositiveWeightRegion x d n hn) :
    actualBoundaryDefiningCandidate x d n hn p = 0 ↔ p ∈ actualBoundary x d n hn := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  constructor
  · intro hz
    by_contra hb
    have hw : ∀ i : ActualBoundaryChartIndex x d n hn, (actualBoundaryPartition x d n hn i) p = 0 := by
      intro i
      by_contra hwi
      have hs := actualBoundaryPartition_subordinate x d n hn i (subset_closure hwi)
      have hh := actualBoundaryChartHeight_pos x d n hn i p hb hs
      have hnw := (actualBoundaryPartition x d n hn).nonneg i p
      have ht : actualWeightedBoundaryHeight x d n hn i p ≤ actualBoundaryDefiningCandidate x d n hn p := by
        exact Finset.single_le_sum (fun j _ => mul_nonneg
          ((actualBoundaryPartition x d n hn).nonneg j p)
          (actualBoundaryChartHeight_nonneg x d n hn j p)) (Finset.mem_univ i)
      rw [hz] at ht
      have hwpos : 0 < (actualBoundaryPartition x d n hn i) p := lt_of_le_of_ne hnw (Ne.symm hwi)
      exact (not_lt_of_ge ht) (mul_pos hwpos hh)
    have hzsum : actualBoundaryWeightSum x d n hn p = 0 := Finset.sum_eq_zero (fun i _ => hw i)
    change 0 < actualBoundaryWeightSum x d n hn p at hp
    rw [hzsum] at hp
    exact (lt_irrefl 0) hp
  · exact actualBoundaryDefiningCandidate_zero x d n hn p
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryChartHeight_pos
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryPositiveWeightRegion_open
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryDefiningCandidate_zero_iff
