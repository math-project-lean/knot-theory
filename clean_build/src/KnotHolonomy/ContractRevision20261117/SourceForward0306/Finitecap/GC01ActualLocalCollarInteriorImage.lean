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


theorem actualLocalCollar_image_originalInterior (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∀ C : LocalBoundaryFlowChart (actualBoundary x d n hn) γ p,
    ∀ b ∈ C.domain ∩ actualBoundary x d n hn, ∀ t ∈ Set.Ioo 0 C.time,
      γ (b,t) ∈ (chartAt (EuclideanHalfSpace 4) p).source ∧
      0 < (extChartAt (modelWithCornersEuclideanHalfSpace 4) p (γ (b,t))).ofLp 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  intro C b hb t ht
  let z := boundaryTimeEncode4 (extChartAt I p b) t
  have hz := C.encode_mem b hb t ⟨ht.1.le,ht.2⟩
  have htarget := C.maps_to_native hz
  have hread := C.readback b hb t ⟨ht.1.le,ht.2⟩
  have hsource := (extChartAt I p).map_target htarget
  have hsrc : γ (b,t) ∈ (chartAt (EuclideanHalfSpace 4) p).source := by
    rw [hread]
    simpa only [extChartAt,OpenPartialHomeomorph.extend_source] using hsource
  have hzero := actualBoundary_normal_zero_in_chart x d n hn p b hb.2 (C.domain_chartSource hb.1)
  have hzt : z.ofLp 0 = t := boundaryTimeEncode4_normal _ hzero t
  have hsign := C.positive z hz.1
  have hnonneg : 0 ≤ (C.chart z).ofLp 0 := hsign.1.mpr (by rw [hzt]; exact ht.1.le)
  have hne : (C.chart z).ofLp 0 ≠ 0 := by
    intro h
    have hh := hsign.2.mp h
    rw [hzt] at hh
    exact (ne_of_gt ht.1) hh
  refine ⟨hsrc,?_⟩
  rw [hread,(extChartAt I p).right_inv htarget]
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

#print axioms actualLocalCollar_image_originalInterior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
