import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarCoordinateGerm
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


theorem actualCollarFullCoordinateMap_hasFDerivAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∀ C : LocalBoundaryFlowChart (actualBoundary x d n hn) γ p.val,
    ∀ z : EuclideanSpace ℝ (Fin 4),
      tangentialProjectCLM4 z ∈ (actualBoundaryPartialChart x d n hn p).target →
      ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val ∈ C.domain →
      z.ofLp 0 ∈ Set.Ioo 0 C.time →
      HasFDerivAt (actualCollarFullCoordinateMap x d n hn p γ)
        (fderiv ℝ (C.chart : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) z) z := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro C z hu hb ht
  let bc := actualBoundaryPartialChart x d n hn p
  have huE := tangentialProjectCLM4.continuous.continuousAt.eventually (bc.open_target.mem_nhds hu)
  have hbcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 4) => (bc.symm (tangentialProjectCLM4 w)).val) z :=
    continuous_subtype_val.continuousAt.comp
      ((bc.symm.continuousOn.continuousAt (bc.open_target.mem_nhds hu)).comp
        tangentialProjectCLM4.continuous.continuousAt)
  have hbE := hbcont.eventually (C.domain_open.mem_nhds hb)
  have htE := (EuclideanSpace.proj (0 : Fin 4)).continuous.continuousAt.eventually
    (isOpen_Ioo.mem_nhds ht)
  have he : actualCollarFullCoordinateMap x d n hn p γ =ᶠ[𝓝 z] (C.chart : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) := by
    filter_upwards [huE,hbE,htE] with w hwu hwb hwt
    exact actualCollarFullCoordinateMap_readback x d n hn p γ C w hwu hwb ⟨hwt.1.le,hwt.2⟩
  let I := modelWithCornersEuclideanHalfSpace 4
  let b := bc.symm (tangentialProjectCLM4 z)
  have hbase : extChartAt I p.val b.val = tangentialInsertCLM4 (tangentialProjectCLM4 z) := by
    rw [actualBoundaryPartialChart_inverse x d n hn p _ hu]
    exact (extChartAt I p.val).right_inv (actualBoundaryPartialChart_target_insert x d n hn p _ hu)
  have henc : boundaryTimeEncode4 (extChartAt I p.val b.val) (z.ofLp 0) = z := by
    rw [hbase]
    exact tangentNormalSplit4.symm_apply_apply z
  have hsrc := C.encode_mem b.val ⟨hb,b.property⟩ (z.ofLp 0) ⟨ht.1.le,ht.2⟩
  rw [henc] at hsrc
  have hpositive : positiveHalf4 ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous).mem_nhds ht.1)
      (fun w hw => by
        change 0 ≤ w.ofLp 0
        exact le_of_lt hw)
  have hS : C.chart.source ∩ positiveHalf4 ∈ 𝓝 z :=
    Filter.inter_mem (C.chart.open_source.mem_nhds hsrc.1) hpositive
  have hd : DifferentiableAt ℝ (C.chart : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) z :=
    ((C.smooth z hsrc).contDiffAt hS).differentiableAt (by simp)
  exact hd.hasFDerivAt.congr_of_eventuallyEq he

#print axioms actualCollarFullCoordinateMap_hasFDerivAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
