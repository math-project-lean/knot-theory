import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundaryChartRestriction
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

def nativeHalfBoundary4 : Set (EuclideanHalfSpace 4) := {z | z.val.ofLp 0 = 0}

/-- Original native charts restrict to actual boundary charts. Both locus
readbacks are proved from the original half-space manifold, not assumed. -/
def actualBoundaryChartHomeomorph (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ↥{b : actualBoundary x d n hn | b.val ∈ (chartAt (EuclideanHalfSpace 4) p).source} ≃ₜ
      ↥{z : nativeHalfBoundary4 | z.val ∈ (chartAt (EuclideanHalfSpace 4) p).target} := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  refine boundaryChartRestriction (actualBoundary x d n hn) nativeHalfBoundary4
    (chartAt (EuclideanHalfSpace 4) p) ?_ ?_
  · intro b hs hb
    exact actualBoundary_normal_zero_in_chart x d n hn p b hb hs
  · intro z hz hzero
    have hzI : I.symm (I z) = z := I.left_inv z
    have ht : I z ∈ (extChartAt I p).target := ⟨z.property,by
      change I.symm (I z) ∈ (chartAt (EuclideanHalfSpace 4) p).target
      rwa [hzI]⟩
    have h := actualChart_normal_zero_boundary x d n hn p (I z) ht hzero
    change (chartAt (EuclideanHalfSpace 4) p).symm (I.symm (I z)) ∈ _ at h
    rwa [hzI] at h

#print axioms actualBoundaryChartHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
