import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarCoordinateDerivative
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



theorem actualCollarFullCoordinateMap_det_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∀ C : OrientedLocalBoundaryFlowChart (actualBoundary x d n hn) γ p.val,
    ∀ z : EuclideanSpace ℝ (Fin 4),
      tangentialProjectCLM4 z ∈ (actualBoundaryPartialChart x d n hn p).target →
      ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val ∈ C.domain →
      z.ofLp 0 ∈ Set.Ioo 0 C.time →
      0 < (fderiv ℝ (actualCollarFullCoordinateMap x d n hn p γ) z).toLinearMap.det := by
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
  have hpos := C.positive_jacobian b.val ⟨hb,b.property⟩ (z.ofLp 0) ⟨ht.1.le,ht.2⟩
  rw [henc] at hpos
  rw [actualCollarFullCoordinateMap_derivative x d n hn p γ C.toLocalBoundaryFlowChart z hu hb ht]
  exact hpos

theorem actualCollarFullCoordinateMap_canonical_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∀ C : CalibratedLocalBoundaryFlowChart (actualBoundary x d n hn) γ p.val
      (actualFilledPointCalibration x d n hn p.val),
    ∀ z : EuclideanSpace ℝ (Fin 4),
      tangentialProjectCLM4 z ∈ (actualBoundaryPartialChart x d n hn p).target →
      ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val ∈ C.domain →
      z.ofLp 0 ∈ Set.Ioo 0 C.time →
      let b := ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val
      0 < actualFilledPointCalibration x d n hn p.val (γ (b,z.ofLp 0)) *
        (fderiv ℝ (actualCollarFullCoordinateMap x d n hn p γ) z).toLinearMap.det *
        actualFilledPointCalibration x d n hn p.val b := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro C z hu hb ht
  dsimp only
  let b := (actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)
  have hpos := actualCollarFullCoordinateMap_det_positive x d n hn p γ C.toOrientedLocalBoundaryFlowChart z hu hb ht
  have hcal := C.calibration_transport b.val ⟨hb,b.property⟩ (z.ofLp 0) ⟨ht.1.le,ht.2⟩
  have hsq : actualFilledPointCalibration x d n hn p.val b.val ^ 2 = 1 :=
    actualFilledCoordinateCalibration_sq x d n p.val _
  rw [hcal]
  let D := (fderiv ℝ (actualCollarFullCoordinateMap x d n hn p γ) z).toLinearMap.det
  let a := actualFilledPointCalibration x d n hn p.val b.val
  change 0 < a * D * a
  have he : a * D * a = a ^ 2 * D := by ring
  rw [he,hsq,one_mul]
  exact hpos

#print axioms actualCollarFullCoordinateMap_det_positive
#print axioms actualCollarFullCoordinateMap_canonical_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
