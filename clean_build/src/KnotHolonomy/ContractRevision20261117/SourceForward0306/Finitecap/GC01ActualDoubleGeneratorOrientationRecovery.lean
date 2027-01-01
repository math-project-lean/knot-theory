import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleOrientedGenerators
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleInteriorOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualReverseMixedSeamOrientation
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
theorem actualDoubleGenerator_calibrated_positive (x : TargetSpectralPoint)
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
    (hi : ∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let G := actualDoubleGeneratorChart x d n hn U ε hU (collarProductHomeomorph B ε γ H) he
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ γ (B ×ˢ Set.Ico 0 ε) →
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞ (collarInverseMap B ε γ H) U →
    ∀ K : (k : B) → CalibratedLocalBoundaryFlowChart B γ k.val
      (actualFilledPointCalibration x d n hn k.val),
    ∀ s : Finset B, B ⊆ ⋃ k ∈ s, (K k).domain → (∀ k ∈ s, ε ≤ (K k).time) →
    ∀ i j : ActualDoubleGenerator x d n hn,
    ∀ u ∈ (G i).target ∩ (G i).symm ⁻¹' (G j).source,
      0 < actualDoubleGeneratorCalibration x d n hn j (G j ((G i).symm u)) *
        (fderiv ℝ (fun v => G j ((G i).symm v)) u).toLinearMap.det *
        actualDoubleGeneratorCalibration x d n hn i u := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  dsimp only
  intro hforward hinverse K s hcover htime i j
  cases i with
  | inl a =>
    cases j with
    | inl b => exact actualDoubleInterior_all_calibrated_positive x d n hn a.1 b.1 a.2 b.2
    | inr p => exact actualInteriorToSeam_finiteCover_positive x d n hn ε γ H hH hU he hi p a.1 a.2 hforward hinverse K s hcover htime
  | inr p =>
    cases j with
    | inl a => exact actualSeamToInterior_finiteCover_positive x d n hn ε γ H hH hU he hi p a.1 a.2 K s hcover htime
    | inr q => exact actualOriginalSeamPair_calibrated_positive x d n hn U ε hU (collarProductHomeomorph B ε γ H) he p q

#print axioms actualDoubleGenerator_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
