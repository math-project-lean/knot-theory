import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeBoundaryEncode
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

theorem actualChart_boundary_iff_normal_zero (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p b : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    b ∈ (chartAt (EuclideanHalfSpace 4) p).source →
      (b ∈ actualBoundary x d n hn ↔
        (extChartAt (modelWithCornersEuclideanHalfSpace 4) p b).ofLp 0 = 0) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  intro hs
  have hes : b ∈ (extChartAt I p).source := by
    simpa only [extChartAt,OpenPartialHomeomorph.extend_source] using hs
  constructor
  · intro hb; exact actualBoundary_normal_zero_in_chart x d n hn p b hb hs
  · intro hzero
    have h := actualChart_normal_zero_boundary x d n hn p (extChartAt I p b)
      ((extChartAt I p).map_source hes) hzero
    rwa [(extChartAt I p).left_inv hes] at h

/-- The original interior is exactly the strictly positive normal part of
every original chart, on that chart's actual source. -/
theorem actualChart_interior_iff_normal_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p b : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    b ∈ (chartAt (EuclideanHalfSpace 4) p).source →
      (b ∈ (actualBoundary x d n hn)ᶜ ↔
        0 < (extChartAt (modelWithCornersEuclideanHalfSpace 4) p b).ofLp 0) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro hs
  have hiff := actualChart_boundary_iff_normal_zero x d n hn p b hs
  have hnonneg : 0 ≤ (extChartAt (modelWithCornersEuclideanHalfSpace 4) p b).ofLp 0 :=
    ((chartAt (EuclideanHalfSpace 4) p) b).property
  constructor
  · intro hb
    by_contra h
    exact hb (hiff.mpr (le_antisymm (le_of_not_gt h) hnonneg))
  · intro hpos hb
    rw [hiff.mp hb] at hpos
    exact (lt_irrefl 0) hpos

theorem actualChart_positive_inverse_interior (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ z ∈ (extChartAt I p).target, 0 < z.ofLp 0 →
      (extChartAt I p).symm z ∈ (actualBoundary x d n hn)ᶜ := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro z hz hp
  have hs : (extChartAt I p).symm z ∈ (chartAt (EuclideanHalfSpace 4) p).source :=
    (chartAt (EuclideanHalfSpace 4) p).symm.map_source hz.2
  apply (actualChart_interior_iff_normal_positive x d n hn p _ hs).mpr
  rw [(extChartAt I p).right_inv hz]
  exact hp

#print axioms actualChart_boundary_iff_normal_zero
#print axioms actualChart_interior_iff_normal_positive
#print axioms actualChart_positive_inverse_interior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
