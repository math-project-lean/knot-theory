import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedSeamLocalInputs
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedSeamFullGerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedCollarDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSeamSideLinearFactor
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
theorem actualSeamToInterior_actualDerivative (x : TargetSpectralPoint)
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
    (p k : actualBoundary x d n hn) (side : Bool) (q : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
      (actualBoundaryPartialChart x d n hn p)
    let D := actualDoubleInteriorChart x d n hn side q
    ∀ K : LocalBoundaryFlowChart B γ k.val, ε ≤ K.time →
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source,
      ((actualBoundaryPartialChart x d n hn p).symm u.1).val ∈ K.domain →
      let v := tangentNormalSplit4.symm (u.1,signedNormal side u.2)
      HasFDerivAt (fun w => D (C.symm w))
        (tangentNormalSplit4.toContinuousLinearMap.comp
          ((fderiv ℝ (actualMixedCollarFullCoordinateMap x d n hn p q γ) v).comp
            (tangentNormalSplit4.symm.toContinuousLinearMap.comp (actualSeamSideLinear side)))) u := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
    (actualBoundaryPartialChart x d n hn p)
  let D := actualDoubleInteriorChart x d n hn side q
  dsimp only
  intro K hε u hu hb
  let v := tangentNormalSplit4.symm (u.1,signedNormal side u.2)
  let M := actualMixedCollarFullCoordinateMap x d n hn p q γ
  have h := actualSeamToInterior_actualLocalInputs x d n hn ε γ H hH hU he hi p k side q K hε u hu hb
  have hm : DifferentiableAt ℝ M v :=
    (actualMixedCollar_threeMap_hasFDerivAt x d n hn p k q γ K v h.1 h.2.1 h.2.2.1 h.2.2.2).differentiableAt
  have hl := tangentNormalSplit4.symm.toContinuousLinearMap.hasFDerivAt.comp u
    (actualSeamSideLinear side).hasFDerivAt
  have hvalue : tangentNormalSplit4.symm (actualSeamSideLinear side u) = v := by
    rw [actualSeamSideLinear_apply]
  have hm' : HasFDerivAt M (fderiv ℝ M v)
      (tangentNormalSplit4.symm (actualSeamSideLinear side u)) := hvalue.symm ▸ hm.hasFDerivAt
  have hd := tangentNormalSplit4.toContinuousLinearMap.hasFDerivAt.comp u (hm'.comp u hl)
  have heq : (fun w => D (C.symm w)) =ᶠ[𝓝 u]
      (fun w => tangentNormalSplit4 (M (tangentNormalSplit4.symm (actualSeamSideLinear side w)))) := by
    filter_upwards [actualSeamToInterior_fullCoordinate_germ x d n hn ε γ H hH hU he p side q u hu] with w hw
    rw [actualSeamSideLinear_apply]
    exact hw
  exact hd.congr_of_eventuallyEq heq

#print axioms actualSeamToInterior_actualDerivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
