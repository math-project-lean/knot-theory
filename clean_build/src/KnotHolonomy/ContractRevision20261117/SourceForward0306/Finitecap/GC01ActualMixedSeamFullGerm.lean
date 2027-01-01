import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedSeamFullReadback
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
theorem actualSeamToInterior_fullCoordinate_germ (x : TargetSpectralPoint)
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
    (p : actualBoundary x d n hn) (side : Bool) (q : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
      (actualBoundaryPartialChart x d n hn p)
    let D := actualDoubleInteriorChart x d n hn side q
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source,
      (fun v => D (C.symm v)) =ᶠ[𝓝 u] (fun v => tangentNormalSplit4
        (actualMixedCollarFullCoordinateMap x d n hn p q γ
          (tangentNormalSplit4.symm (v.1,signedNormal side v.2)))) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
    (actualBoundaryPartialChart x d n hn p)
  let D := actualDoubleInteriorChart x d n hn side q
  dsimp only
  intro u hu
  filter_upwards [(C.symm.trans D).open_source.mem_nhds hu] with v hv
  exact actualSeamToInterior_fullCoordinate_readback x d n hn ε γ H hH hU he p side q v hv

#print axioms actualSeamToInterior_fullCoordinate_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
