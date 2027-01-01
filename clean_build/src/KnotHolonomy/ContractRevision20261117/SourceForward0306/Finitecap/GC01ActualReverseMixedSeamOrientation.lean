import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleReverseCalibration
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedSeamFiniteCover
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace

/-- Mixed seam to original-interior transition uses the actual native collar
forward map and a fixed copy's signed time. The original boundary inverse,
all overlap domains and the exact resulting native map are matched here. -/
theorem actualInteriorToSeam_finiteCover_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val)
    (hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (he : ∀ z, collarProductHomeomorph (actualBoundary x d n hn) ε γ H z ∈
      subsetBoundary (actualBoundary x d n hn)
        (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (hi : ∀ b ∈ actualBoundary x d n hn, γ (b,0) = b)
    (p : actualBoundary x d n hn) (side : Bool) (q : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
      (actualBoundaryPartialChart x d n hn p)
    let D := actualDoubleInteriorChart x d n hn side q
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ γ (B ×ˢ Set.Ico 0 ε) →
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
      (collarInverseMap B ε γ H) U →
    ∀ K : (k : B) → CalibratedLocalBoundaryFlowChart B γ k.val
      (actualFilledPointCalibration x d n hn k.val),
    ∀ s : Finset B, B ⊆ ⋃ k ∈ s, (K k).domain → (∀ k ∈ s, ε ≤ (K k).time) →
    ∀ u ∈ D.target ∩ D.symm ⁻¹' C.source,
      0 < actualSeamCoordinateCalibration x d n hn p (C (D.symm u)) *
        (fderiv ℝ (fun w => C (D.symm w)) u).toLinearMap.det *
        actualDoubleRawInteriorCalibration x d n side q u := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
    (actualBoundaryPartialChart x d n hn p)
  let D := actualDoubleInteriorChart x d n hn side q
  dsimp only
  intro hforward hinverse K s hcover htime u hu
  have hT : ContDiffOn ℝ ∞ (C.symm.trans D) (C.symm.trans D).source :=
    actualSeamToInterior_smooth x d n hn ε γ H hH hU he p side q hforward
  have hS : ContDiffOn ℝ ∞ (C.symm.trans D).symm (C.symm.trans D).target :=
    actualInteriorToSeam_smooth x d n hn ε γ H hU he p side q hinverse
  have hp := actualSeamToInterior_finiteCover_positive x d n hn ε γ H hH hU he hi p side q K s hcover htime
  exact actualDoubleOverlap_calibrated_reverse (C.symm.trans D) hT hS
    (actualSeamCoordinateCalibration x d n hn p) (actualDoubleRawInteriorCalibration x d n side q)
    (actualSeamCoordinateCalibration_sq x d n hn p) (actualDoubleRawInteriorCalibration_sq x d n side q)
    hp u hu

#print axioms actualInteriorToSeam_finiteCover_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
