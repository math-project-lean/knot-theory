import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedSeamDeterminant
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleRawCalibration
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedCollarOrientation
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
theorem actualSeamToInterior_calibrated_positive (x : TargetSpectralPoint)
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
    ∀ K : CalibratedLocalBoundaryFlowChart B γ k.val
      (actualFilledPointCalibration x d n hn k.val), ε ≤ K.time →
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source,
      ((actualBoundaryPartialChart x d n hn p).symm u.1).val ∈ K.domain →
      0 < actualDoubleRawInteriorCalibration x d n side q (D (C.symm u)) *
        (fderiv ℝ (fun w => D (C.symm w)) u).toLinearMap.det *
        actualSeamCoordinateCalibration x d n hn p u := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let Bdy := actualBoundary x d n hn
  let U := range (fun z : ↥(Bdy ×ˢ Set.Ico 0 ε) => γ z.val)
  let C := collarDoubleEuclideanSeam Bdy U ε hU (collarProductHomeomorph Bdy ε γ H) he p
    (actualBoundaryPartialChart x d n hn p)
  let D := actualDoubleInteriorChart x d n hn side q
  dsimp only
  intro K hε u hu hb
  let v := tangentNormalSplit4.symm (u.1,signedNormal side u.2)
  let b := (actualBoundaryPartialChart x d n hn p).symm u.1
  let y := γ (b.val,signedNormal side u.2)
  let A := actualFilledPointCalibration x d n hn q y
  let B := actualFilledPointCalibration x d n hn p.val b.val
  let J := (fderiv ℝ (actualMixedCollarFullCoordinateMap x d n hn p q γ) v).toLinearMap.det
  let s : ℝ := if side then 1 else -1
  have h := actualSeamToInterior_actualLocalInputs x d n hn ε γ H hH hU he hi p k side q
    K.toLocalBoundaryFlowChart hε u hu hb
  have hm := actualMixedCollar_canonical_positive x d n hn p k q γ K v h.1 h.2.1 h.2.2.1 h.2.2.2
  have hc := tangentNormalSplit4.apply_symm_apply (u.1,signedNormal side u.2)
  have hp := congrArg Prod.fst hc
  have ht := congrArg Prod.snd hc
  change tangentialProjectCLM4 v = u.1 at hp
  change v.ofLp 0 = signedNormal side u.2 at ht
  dsimp only at hm
  rw [hp,ht] at hm
  have hr := actualSeamToInterior_coordinate_readback x d n hn ε γ H hH hU he p side q u hu
  have hOut : actualDoubleRawInteriorCalibration x d n side q (D (C.symm u)) = s * A :=
    (congrArg (actualDoubleRawInteriorCalibration x d n side q) hr.2.2.2).trans
      (actualDoubleRawInteriorCalibration_readback x d n hn side q y)
  have hBase : actualSeamCoordinateCalibration x d n hn p u = B :=
    actualSeamCalibration_inverseBase x d n hn p u hr.1
  have hDet : (fderiv ℝ (fun w => D (C.symm w)) u).toLinearMap.det = J * s :=
    actualSeamToInterior_actualDeterminant x d n hn ε γ H hH hU he hi p k side q
      K.toLocalBoundaryFlowChart hε u hu hb
  rw [hOut,hBase,hDet]
  have hs : s ^ 2 = 1 := by cases side <;> norm_num [s]
  have heq : (s * A) * (J * s) * B = A * J * B := by
    calc
      (s * A) * (J * s) * B = s ^ 2 * (A * J * B) := by ring
      _ = A * J * B := by rw [hs,one_mul]
  exact lt_of_lt_of_eq hm heq.symm

#print axioms actualSeamToInterior_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
