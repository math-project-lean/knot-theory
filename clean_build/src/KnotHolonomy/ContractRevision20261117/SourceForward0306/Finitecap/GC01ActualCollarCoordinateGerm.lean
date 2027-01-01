import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCalibratedLocalCollarChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryModelDifferential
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

def actualCollarFullCoordinateMap (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  fun z => extChartAt (modelWithCornersEuclideanHalfSpace 4) p.val
    (γ (((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val,z.ofLp 0))

/-- Actual SAME global collar in its original full chart equals the retained
ODE chart at every encoded positive-time point, not an arbitrary isomorphism. -/
theorem actualCollarFullCoordinateMap_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∀ C : LocalBoundaryFlowChart (actualBoundary x d n hn) γ p.val,
    ∀ z : EuclideanSpace ℝ (Fin 4),
      tangentialProjectCLM4 z ∈ (actualBoundaryPartialChart x d n hn p).target →
      ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val ∈ C.domain →
      z.ofLp 0 ∈ Set.Ico 0 C.time → actualCollarFullCoordinateMap x d n hn p γ z = C.chart z := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  intro C z hu hb ht
  let b := (actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)
  have hbase : extChartAt I p.val b.val = tangentialInsertCLM4 (tangentialProjectCLM4 z) := by
    rw [actualBoundaryPartialChart_inverse x d n hn p _ hu]
    exact (extChartAt I p.val).right_inv (actualBoundaryPartialChart_target_insert x d n hn p _ hu)
  have henc : boundaryTimeEncode4 (extChartAt I p.val b.val) (z.ofLp 0) = z := by
    rw [hbase]
    exact tangentNormalSplit4.symm_apply_apply z
  have hsource := C.encode_mem b.val ⟨hb,b.property⟩ (z.ofLp 0) ht
  have htarget := C.maps_to_native hsource
  have hr := C.readback b.val ⟨hb,b.property⟩ (z.ofLp 0) ht
  change extChartAt I p.val (γ (b.val,z.ofLp 0)) = C.chart z
  rw [hr,(extChartAt I p.val).right_inv htarget,henc]

#print axioms actualCollarFullCoordinateMap_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
