import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarInverseMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFiniteCollarCharts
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

/-- Exact inverse formula in every actually produced local collar chart.
This identifies the inverse of the SAME global homeomorphism, not an unrelated
smooth candidate. Domain/readback obligations are proved from both inverse laws. -/
theorem actualCollarInverse_chart_formula (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (ε : ℝ) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
      (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
        ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val))),
      (∀ z, (H z).val = γ z.val) →
      let β := collarInverseMap (actualBoundary x d n hn) ε γ H
      ∀ (C : LocalBoundaryFlowChart (actualBoundary x d n hn) γ p) (y : CapFilledCarrier x d n),
      y ∈ range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val) →
      (β y).1 ∈ C.domain → (β y).2 < C.time →
      y ∈ (chartAt (EuclideanHalfSpace 4) p).source ∧
      extChartAt I p y ∈ C.chart.target ∩ positiveHalf4 ∧
      (C.chart.symm (extChartAt I p y) - normalProjection4 (C.chart.symm (extChartAt I p y)))
        ∈ (extChartAt I p).target ∧
      β y = ((extChartAt I p).symm
        (C.chart.symm (extChartAt I p y) - normalProjection4 (C.chart.symm (extChartAt I p y))),
        (C.chart.symm (extChartAt I p y)).ofLp 0) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro ε γ H hH C y hy hbase htime
  let β := collarInverseMap (actualBoundary x d n hn) ε γ H
  obtain ⟨hz,hΓ⟩ := collarInverseMap_mem_and_right_inverse
    (actualBoundary x d n hn) ε γ H hH y hy
  have hbC : (β y).1 ∈ C.domain ∩ actualBoundary x d n hn := ⟨hbase,hz.1⟩
  have htC : (β y).2 ∈ Set.Ico 0 C.time := ⟨hz.2.1,htime⟩
  have henc := C.encode_mem (β y).1 hbC (β y).2 htC
  have himg := C.maps_to_native henc
  have hrep := C.readback (β y).1 hbC (β y).2 htC
  have hyrep : y = (extChartAt I p).symm
      (C.chart (boundaryTimeEncode4 (extChartAt I p (β y).1) (β y).2)) :=
    hΓ.symm.trans hrep
  have hys : y ∈ (chartAt (EuclideanHalfSpace 4) p).source := by
    rw [hyrep]
    exact (chartAt (EuclideanHalfSpace 4) p).symm.map_source himg.2
  have hcoord : extChartAt I p y = C.chart (boundaryTimeEncode4 (extChartAt I p (β y).1) (β y).2) := by
    calc
      extChartAt I p y = extChartAt I p ((extChartAt I p).symm
          (C.chart (boundaryTimeEncode4 (extChartAt I p (β y).1) (β y).2))) :=
        congrArg (extChartAt I p) hyrep
      _ = _ := (extChartAt I p).right_inv himg
  have hα : C.chart.symm (extChartAt I p y) = boundaryTimeEncode4 (extChartAt I p (β y).1) (β y).2 := by
    rw [hcoord]
    exact C.chart.left_inv henc.1
  have hbsource : (β y).1 ∈ (extChartAt I p).source := by
    simpa only [extChartAt,OpenPartialHomeomorph.extend_source] using C.domain_chartSource hbase
  have hbzero := actualBoundary_normal_zero_in_chart x d n hn p (β y).1 hz.1
    (C.domain_chartSource hbase)
  refine ⟨hys,?_,?_,?_⟩
  · constructor
    · rw [hcoord]
      exact C.chart.map_source henc.1
    · exact ((chartAt (EuclideanHalfSpace 4) p) y).property
  · rw [hα,boundaryTimeEncode4_start _ hbzero _]
    exact (extChartAt I p).map_source hbsource
  · apply Prod.ext
    · change (β y).1 = (extChartAt I p).symm _
      rw [hα,boundaryTimeEncode4_start _ hbzero _]
      exact ((extChartAt I p).left_inv hbsource).symm
    · change (β y).2 = (C.chart.symm (extChartAt I p y)).ofLp 0
      rw [hα,boundaryTimeEncode4_normal _ hbzero _]

#print axioms actualCollarInverse_chart_formula
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
