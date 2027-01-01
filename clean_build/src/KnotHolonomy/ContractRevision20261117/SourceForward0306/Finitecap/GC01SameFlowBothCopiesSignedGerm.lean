import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFirstCopyInverseHalfPositive
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSeamSideLinearFactor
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

/-- Both actual seam-copy inclusions over this native flow chart have its signed inverse germ on the closed half-space, including the boundary. -/
theorem actualCopySeam_sameFlow_signed_inverse_germ (x : TargetSpectralPoint)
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
    ∀ C : LocalBoundaryFlowChart B γ p.val,
    ∀ side : Bool, ∀ z : EuclideanSpace ℝ (Fin 4),
      tangentialProjectCLM4 z ∈ bc.target →
      (bc.symm (tangentialProjectCLM4 z)).val ∈ C.domain →
      z.ofLp 0 ∈ Set.Ico 0 (min C.time ε) →
      (fun w => tangentNormalSplit4.symm (collarDoubleEuclideanSeam B U ε hU e he p bc
        (inclusion (actualBoundary x d n hn) side (E.symm w)))) =ᶠ[𝓝[positiveHalf4] (C.chart z)]
        (fun w => tangentNormalSplit4.symm (actualSeamSideLinear side (tangentNormalSplit4 (C.chart.symm w)))) := by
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
  have hy := C.chart.map_source hz.1
  let y := C.chart z
  have hcont : ContinuousAt (C.chart.symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) y :=
    C.chart.symm.continuousOn.continuousAt (C.chart.open_target.mem_nhds hy)
  have hlim : Tendsto C.chart.symm (𝓝 y) (𝓝 z) := by
    simpa only [y,C.chart.left_inv hz.1] using hcont.tendsto
  have hbc : ContinuousAt (fun v => (b v).val) z :=
    continuous_subtype_val.continuousAt.comp ((bc.symm.continuousOn.continuousAt
      (bc.open_target.mem_nhds hu)).comp tangentialProjectCLM4.continuous.continuousAt)
  have htlim := (EuclideanSpace.proj (0 : Fin 4)).continuous.continuousAt (x := z)
  have good : ∀ᶠ v in 𝓝 z, tangentialProjectCLM4 v ∈ bc.target ∧
      (b v).val ∈ C.domain ∧ v.ofLp 0 < min C.time ε := by
    filter_upwards [tangentialProjectCLM4.continuous.continuousAt.eventually (bc.open_target.mem_nhds hu),
      hbc.eventually (C.domain_open.mem_nhds hb), htlim.eventually (isOpen_Iio.mem_nhds ht.2)] with v h1 h2 h3
    exact ⟨h1,h2,h3⟩
  filter_upwards [(hlim.eventually good).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (C.chart.open_target.mem_nhds hy),self_mem_nhdsWithin] with w hw hwt hwH
  let v := C.chart.symm w
  have hv := C.chart.map_target hwt
  have hvw : C.chart v = w := C.chart.right_inv hwt
  have hnon : v ∈ positiveHalf4 := (C.positive v hv).1.mp (hvw.symm ▸ hwH)
  have htc : v.ofLp 0 ∈ Set.Ico 0 C.time := ⟨hnon,lt_of_lt_of_le hw.2.2 (min_le_left _ _)⟩
  have htd : v.ofLp 0 ∈ Set.Ico 0 ε := ⟨hnon,lt_of_lt_of_le hw.2.2 (min_le_right _ _)⟩
  have heq := C.readback (b v).val ⟨hw.2.1,(b v).property⟩ (v.ofLp 0) htc
  rw [enc v hw.1,hvw] at heq
  change tangentNormalSplit4.symm (collarDoubleEuclideanSeam B U ε hU e he p bc
    (inclusion _ side (E.symm w))) = tangentNormalSplit4.symm (actualSeamSideLinear side (tangentNormalSplit4 v))
  let a : BoundedHalfProduct B ε := (b v,⟨v.ofLp 0,htd⟩)
  have hr := (collarDoubleEuclideanSeam_region_copy B U ε hU e he p bc side (e a)).2
  rw [e.symm_apply_apply] at hr
  have hflow : (e a).val = γ ((b v).val,v.ofLp 0) :=
    collarProductHomeomorph_readback B ε γ H hH a
  rw [← heq,← hflow,hr]
  rw [actualSeamSideLinear_apply,tangentNormalSplit4_apply]
  change tangentNormalSplit4.symm (bc (bc.symm (tangentialProjectCLM4 v)),signedNormal side (v.ofLp 0)) = _
  rw [bc.right_inv hw.1]

#print axioms actualCopySeam_sameFlow_signed_inverse_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
