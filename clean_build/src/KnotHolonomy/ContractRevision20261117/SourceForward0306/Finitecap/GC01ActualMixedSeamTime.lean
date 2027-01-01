import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedSeamReadback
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
theorem actualSeamToInterior_signedTime_positive (x : TargetSpectralPoint)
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
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source, 0 < signedNormal side u.2 := by
  dsimp only
  intro u hu
  have h := actualSeamToInterior_coordinate_readback x d n hn ε γ H hH hU he p side q u hu
  have hne : signedNormal side u.2 ≠ 0 := by
    intro ht
    have hinside := h.2.2.1.2
    rw [ht,hi _ ((actualBoundaryPartialChart x d n hn p).symm u.1).property] at hinside
    exact hinside ((actualBoundaryPartialChart x d n hn p).symm u.1).property
  exact lt_of_le_of_ne h.2.1.1 (Ne.symm hne)

#print axioms actualSeamToInterior_signedTime_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
