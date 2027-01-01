import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedSeamTime
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCalibratedLocalCollarChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedCollarFactorization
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
theorem actualSeamToInterior_actualLocalInputs (x : TargetSpectralPoint)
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
      tangentialProjectCLM4 v ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
        (actualBoundaryPartialChart x d n hn k)).source ∧
      ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 v)).val ∈ K.domain ∧
      v.ofLp 0 ∈ Set.Ioo 0 K.time ∧
      γ (((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 v)).val,v.ofLp 0) ∈
        (capFilledChartAt x d n hn q).source := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  dsimp only
  intro K hε u hu hb
  have h := actualSeamToInterior_coordinate_readback x d n hn ε γ H hH hU he p side q u hu
  have ht := actualSeamToInterior_signedTime_positive x d n hn ε γ H hH hU he hi p side q u hu
  have hc := tangentNormalSplit4.apply_symm_apply (u.1,signedNormal side u.2)
  have hp := congrArg Prod.fst hc
  have htime := congrArg Prod.snd hc
  change tangentialProjectCLM4 (tangentNormalSplit4.symm (u.1,signedNormal side u.2)) = u.1 at hp
  change (tangentNormalSplit4.symm (u.1,signedNormal side u.2)).ofLp 0 = signedNormal side u.2 at htime
  rw [hp,htime]
  have hk : (actualBoundaryPartialChart x d n hn p).symm u.1 ∈
      (actualBoundaryPartialChart x d n hn k).source := K.domain_chartSource hb
  exact ⟨⟨h.1,hk⟩,hb,⟨ht,lt_of_lt_of_le h.2.1.2 hε⟩,h.2.2.1.1⟩

#print axioms actualSeamToInterior_actualLocalInputs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
