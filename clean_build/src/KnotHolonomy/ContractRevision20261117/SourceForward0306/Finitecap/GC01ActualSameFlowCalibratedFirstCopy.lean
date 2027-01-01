import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleSmoothAtlas
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SameFlowBothCopiesSignedJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualChosenSeamCharts
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSeamPairOrientation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Topology
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The canonical seam calibration at the literal image of the first inclusion equals
the original filled-chart calibration at its native input, including at time zero. -/
theorem actualSameFlowFirstCopy_calibrated_seam_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (ε : ℝ)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val)
    (hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val))) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let e := collarProductHomeomorph B ε γ H
    ∀ he : ∀ a, e a ∈ subsetBoundary B U ↔ a ∈ boundedHalfBoundary B ε,
    ∀ C : CalibratedLocalBoundaryFlowChart B γ p.val (actualFilledPointCalibration x d n hn p.val),
    let bc := actualBoundaryPartialChart x d n hn p
    let E := extChartAt I p.val
    ∀ z : EuclideanSpace ℝ (Fin 4), tangentialProjectCLM4 z ∈ bc.target →
      (bc.symm (tangentialProjectCLM4 z)).val ∈ C.domain →
      z.ofLp 0 ∈ Set.Ico 0 (min C.time ε) →
      let target := (fun w => collarDoubleEuclideanSeam B U ε hU e he p bc (inclusion B true (E.symm w)))
      let transition := (fun w => tangentNormalSplit4.symm (target w))
      let y := C.chart z
      let S := actualSeamCoordinateCalibration x d n hn p (target y)
      let F := actualFilledCoordinateCalibration x d n p.val (I.symm y)
      S = F ∧ 0 < S * (fderivWithin ℝ transition (C.chart.target ∩ positiveHalf4) y).toLinearMap.det * F := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  dsimp only
  intro heqB C z hu hb ht
  let bc := actualBoundaryPartialChart x d n hn p
  let E := extChartAt I p.val
  let b := bc.symm (tangentialProjectCLM4 z)
  have hbs : b ∈ bc.source := bc.map_target hu
  have hbc : bc b = tangentialProjectCLM4 z := bc.right_inv hu
  have hmodel := actualBoundaryPartialChart_forward_model x d n hn p b hbs
  have he : E b.val = tangentialInsertCLM4 (tangentialProjectCLM4 z) := by
    change E ((actualBoundaryPartialChart x d n hn p).symm _).val = _
    rw [actualBoundaryPartialChart_inverse x d n hn p _ hu]
    exact E.right_inv (actualBoundaryPartialChart_target_insert x d n hn p _ hu)
  have henc : boundaryTimeEncode4 (E b.val) (z.ofLp 0) = z := by
    rw [he]
    exact tangentNormalSplit4.symm_apply_apply z
  have htC : z.ofLp 0 ∈ Set.Ico 0 C.time := ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have htD : z.ofLp 0 ∈ Set.Ico 0 ε := ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hflow := C.readback b.val ⟨hb,b.property⟩ (z.ofLp 0) htC
  have hz := C.encode_mem b.val ⟨hb,b.property⟩ (z.ofLp 0) htC
  rw [henc] at hflow hz
  have hy := C.maps_to_native hz
  have hpoint : SourceCapFilledChartedSpace.capFilledChartAt x d n hn p.val (γ (b.val,z.ofLp 0)) = I.symm (C.chart z) := by
    apply I.injective
    change E (γ (b.val,z.ofLp 0)) = _
    rw [hflow,E.right_inv hy,I.right_inv]
    exact (extChartAt_target_subset_range p.val hy)
  let a : BoundedHalfProduct B ε := (b,⟨z.ofLp 0,htD⟩)
  have hraw := (collarDoubleEuclideanSeam_region_copy B U ε hU e heqB p bc true (e a)).2
  rw [e.symm_apply_apply] at hraw
  have heflow : (e a).val = γ (b.val,z.ofLp 0) := collarProductHomeomorph_readback B ε γ H hH a
  rw [heflow] at hraw
  have hcal := C.calibration_transport b.val ⟨hb,b.property⟩ (z.ofLp 0) htC
  change actualFilledCoordinateCalibration x d n p.val _ = actualFilledCoordinateCalibration x d n p.val _ at hcal
  rw [hpoint,hmodel] at hcal
  have heq : actualSeamCoordinateCalibration x d n hn p (collarDoubleEuclideanSeam B U ε hU e heqB p bc
      (inclusion _ true (E.symm (C.chart z)))) = actualFilledCoordinateCalibration x d n p.val (I.symm (C.chart z)) := by
    rw [← hflow,hraw]
    exact hcal.symm
  refine ⟨heq,?_⟩
  rw [heq]
  have hp := actualCopySeam_sameFlow_signed_det x d n hn p ε γ H hH hU heqB C.toOrientedLocalBoundaryFlowChart true z hu hb ht
  simp only [ite_true,one_mul] at hp
  have hs := actualFilledCoordinateCalibration_sq x d n p.val (I.symm (C.chart z))
  rw [mul_right_comm,← sq,hs,one_mul]
  exact hp
#print axioms actualSameFlowFirstCopy_calibrated_seam_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
