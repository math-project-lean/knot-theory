import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SameFlowBothCopiesSignedGerm
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Filter Topology
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The actual one-sided seam map has positive Jacobian on the first copy and negative Jacobian on the second, through zero native normal time. -/
theorem actualCopySeam_sameFlow_signed_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (ε : ℝ)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val)
    (hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val))) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let e := collarProductHomeomorph B ε γ H
    let bc := actualBoundaryPartialChart x d n hn p
    let E := extChartAt (modelWithCornersEuclideanHalfSpace 4) p.val
    ∀ he : ∀ a, e a ∈ subsetBoundary B U ↔ a ∈ boundedHalfBoundary B ε,
    ∀ C : OrientedLocalBoundaryFlowChart B γ p.val,
    ∀ side : Bool, ∀ z : EuclideanSpace ℝ (Fin 4),
      tangentialProjectCLM4 z ∈ bc.target →
      (bc.symm (tangentialProjectCLM4 z)).val ∈ C.domain →
      z.ofLp 0 ∈ Set.Ico 0 (min C.time ε) →
      0 < (if side then (1 : ℝ) else -1) * (fderivWithin ℝ (fun w => tangentNormalSplit4.symm (collarDoubleEuclideanSeam B U ε hU e he p bc
        (inclusion (actualBoundary x d n hn) side (E.symm w)))) (C.chart.target ∩ positiveHalf4)
        (C.chart z)).toLinearMap.det := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  let bc := actualBoundaryPartialChart x d n hn p
  let E := extChartAt (modelWithCornersEuclideanHalfSpace 4) p.val
  dsimp only
  intro he C side z hu hb ht
  let b := fun v : EuclideanSpace ℝ (Fin 4) => bc.symm (tangentialProjectCLM4 v)
  have enc : ∀ v, tangentialProjectCLM4 v ∈ bc.target →
      boundaryTimeEncode4 (E (b v).val) (v.ofLp 0) = v := by
    intro v hv
    have he : E (b v).val = tangentialInsertCLM4 (tangentialProjectCLM4 v) := by
      change E ((actualBoundaryPartialChart x d n hn p).symm _).val = _
      rw [actualBoundaryPartialChart_inverse x d n hn p _ hv]
      exact E.right_inv (actualBoundaryPartialChart_target_insert x d n hn p _ hv)
    rw [he]
    exact tangentNormalSplit4.symm_apply_apply v
  have hz := C.encode_mem (b z).val ⟨hb,(b z).property⟩ (z.ofLp 0)
    ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  rw [enc z hu] at hz
  have hy : C.chart z ∈ C.chart.target ∩ positiveHalf4 :=
    ⟨C.chart.map_source hz.1,(C.positive z hz.1).1.mpr hz.2⟩
  have hg := actualCopySeam_sameFlow_signed_inverse_germ x d n hn p ε γ H hH hU he C.toLocalBoundaryFlowChart side z hu hb ht
  have hgt := hg.filter_mono (nhdsWithin_mono (C.chart z) (Set.inter_subset_right (s := C.chart.target) (t := positiveHalf4)))
  have hpos := actualLocalCollar_inverse_half_det_positive x d n hn p γ C (b z).val
    ⟨hb,(b z).property⟩ (z.ofLp 0) ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  rw [enc z hu] at hpos
  rw [hgt.fderivWithin_eq (hgt.eq_of_nhdsWithin hy)]
  let T := C.chart.target ∩ positiveHalf4
  let y := C.chart z
  let L := (tangentNormalSplit4.symm.toContinuousLinearMap.comp (actualSeamSideLinear side)).comp tangentNormalSplit4.toContinuousLinearMap
  let A := fderivWithin ℝ (C.chart.symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) T y
  have hr : range (modelWithCornersEuclideanHalfSpace 4) = positiveHalf4 := by
    ext v
    constructor
    · rintro ⟨a,ha⟩
      exact ha ▸ a.property
    · intro hv
      exact ⟨⟨v,hv⟩,rfl⟩
  have huT : UniqueDiffOn ℝ T := by
    change UniqueDiffOn ℝ (C.chart.target ∩ positiveHalf4)
    rw [← hr,Set.inter_comm]
    exact (modelWithCornersEuclideanHalfSpace 4).uniqueDiffOn.inter C.chart.open_target
  have hD := (C.inverse_smooth (C.chart z) hy).differentiableWithinAt (by simp)
  have hc := L.hasFDerivAt.comp_hasFDerivWithinAt y hD.hasFDerivWithinAt
  change 0 < _ * (fderivWithin ℝ (L ∘ C.chart.symm) T y).toLinearMap.det
  rw [hc.fderivWithin (huT y hy)]
  have hL : L.toLinearMap.det = if side then 1 else -1 := by
    have hc := LinearMap.det_conj (actualSeamSideLinear side).toLinearMap tangentNormalSplit4.symm.toLinearEquiv
    exact hc.trans (actualSeamSideLinear_det side)
  change 0 < _ * (L.toLinearMap.comp A.toLinearMap).det
  rw [LinearMap.det_comp,hL]
  change 0 < A.toLinearMap.det at hpos
  cases side <;> simpa using hpos

#print axioms actualCopySeam_sameFlow_signed_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
