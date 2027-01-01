import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarCoordinateOrientation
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

/-- Mixed seam to original-interior transition uses the actual native collar
forward map and a fixed copy's signed time. The original boundary inverse,
all overlap domains and the exact resulting native map are matched here. -/


def actualBoundaryChangeFull (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn) (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  tangentNormalSplit4.symm (((actualBoundaryPartialChart x d n hn p).symm.trans
    (actualBoundaryPartialChart x d n hn k)) (tangentialProjectCLM4 z),z.ofLp 0)

theorem actualBoundaryChangeFull_components (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn) (z : EuclideanSpace ℝ (Fin 4)) :
    tangentialProjectCLM4 (actualBoundaryChangeFull x d n hn p k z) =
      ((actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn k))
        (tangentialProjectCLM4 z) ∧
    (actualBoundaryChangeFull x d n hn p k z).ofLp 0 = z.ofLp 0 := by
  have h := tangentNormalSplit4.apply_symm_apply
    (((actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn k))
      (tangentialProjectCLM4 z),z.ofLp 0)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem actualBoundaryChangeFull_sameBase (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn) (z : EuclideanSpace ℝ (Fin 4))
    (hz : tangentialProjectCLM4 z ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn k)).source) :
    (actualBoundaryPartialChart x d n hn k).symm
      (tangentialProjectCLM4 (actualBoundaryChangeFull x d n hn p k z)) =
      (actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z) := by
  rw [(actualBoundaryChangeFull_components x d n hn p k z).1]
  exact (actualBoundaryPartialChart x d n hn k).left_inv hz.2

/-- The original local collar coordinate changes by the actual boundary
transition; basepoint and signed normal time are literally the same. -/
theorem actualCollar_coordinate_change_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (z : EuclideanSpace ℝ (Fin 4))
    (hz : tangentialProjectCLM4 z ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn k)).source) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    actualCollarFullCoordinateMap x d n hn k γ (actualBoundaryChangeFull x d n hn p k z) =
      extChartAt (modelWithCornersEuclideanHalfSpace 4) k.val
        (γ (((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val,z.ofLp 0)) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  unfold actualCollarFullCoordinateMap
  rw [actualBoundaryChangeFull_sameBase x d n hn p k z hz,
    (actualBoundaryChangeFull_components x d n hn p k z).2]

#print axioms actualBoundaryChangeFull_components
#print axioms actualBoundaryChangeFull_sameBase
#print axioms actualCollar_coordinate_change_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
