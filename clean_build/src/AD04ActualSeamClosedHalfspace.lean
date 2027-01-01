import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC12

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Filter Function Manifold Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC01 GC02 GC12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

local notation "LE" => EuclideanSpace ℝ (Fin 4)
local notation "IE" => modelWithCornersEuclideanHalfSpace 4

/-- Value of the original filled coordinate on the literal positive-copy
overlap in the existing GC01 seam chart. The calibrated local native chart
is taken from the very same certificate that chose the reference chart. -/
theorem actualAD04_firstCopySeamClosedHalfspace
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (p : actualBoundary x d n hn) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let bc := actualBoundaryPartialChart x d n hn p
    ∃ (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
      (c : OpenPartialHomeomorph M ((Fin 3 → ℝ) × ℝ))
      (K : CalibratedLocalBoundaryFlowChart B γ p.val
        (actualFilledPointCalibration x d n hn p.val)),
      c ∈ W.atlas.atlas ∧ inclusion B true p.val ∈ c.source ∧
      c (inclusion B true p.val) = (bc p,0) ∧
      bc p ∈ bc.target ∧
      (bc.symm (bc p)).val ∈ K.domain ∧ 0 < K.time ∧
      ∀ q : M, q ∈ range (inclusion B true) → q ∈ c.source →
        (bc.symm (c q).1).val ∈ K.domain → (c q).2 < K.time →
        let z := tangentNormalSplit4.symm (c q)
        (c q).1 ∈ bc.target ∧ 0 ≤ (c q).2 ∧
        z ∈ K.chart.source ∩ positiveHalf4 ∧
        extChartAt IE p.val (projection B q) = K.chart z := by
  let G₁ := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let bc := actualBoundaryPartialChart x d n hn p
  have H := G₁.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H ⊢
  obtain ⟨ε,hε,γ,H,hH,_hf,_hi,hU,he,_hA,_hAeq,_hK,_hT,_hG,hc,hinv,
    _hint,hgen,hzero,hrest⟩ := H
  let U := range (fun z : ↥(B ×ˢ Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  let c := collarDoubleEuclideanSeam B U ε hU e he p bc
  obtain ⟨K,_⟩ := hrest p
  have hp := (hgen p).2 true
  have ht₀ : (0 : ℝ) ∈ Ico 0 ε := ⟨le_rfl,hε⟩
  have hcenter := (hc p p true 0 ht₀).2
  rw [hzero p] at hcenter
  have hpbc : p ∈ bc.source := (hc p p true 0 ht₀).1.mp (by
    rw [hzero p]
    exact hp)
  refine ⟨γ,c,K,(hgen p).1,hp,hcenter,bc.map_source hpbc,?_,K.time_pos,?_⟩
  · rw [bc.left_inv hpbc]
    exact K.center_mem
  intro q hF hq hb htK
  let u := c q
  let z : LE := tangentNormalSplit4.symm u
  have hu : u ∈ c.target := c.map_source hq
  have hqF : c.symm u ∈ range (inclusion B true) := by
    rw [c.left_inv hq]
    exact hF
  obtain ⟨hut,hεt,hcopy⟩ := hinv p true u hu hqF
  change u.2 ∈ Ico 0 ε at hεt
  change c.symm u = inclusion B true (γ ((bc.symm u.1).val,u.2)) at hcopy
  have hsplit : (tangentialProjectCLM4 z,z.ofLp 0) = u := by
    rw [← tangentNormalSplit4_apply]
    exact tangentNormalSplit4.apply_symm_apply u
  have htan : tangentialProjectCLM4 z = u.1 := congrArg Prod.fst hsplit
  have htime : z.ofLp 0 = u.2 := congrArg Prod.snd hsplit
  have hzbase : tangentialProjectCLM4 z ∈ bc.target := htan.symm ▸ hut
  have hzdomain : (bc.symm (tangentialProjectCLM4 z)).val ∈ K.domain := by
    rw [htan]
    exact hb
  have hzt : z.ofLp 0 ∈ Ico 0 K.time := by
    rw [htime]
    exact ⟨hεt.1,htK⟩
  have hbase : extChartAt IE p.val (bc.symm (tangentialProjectCLM4 z)).val =
      tangentialInsertCLM4 (tangentialProjectCLM4 z) := by
    rw [actualBoundaryPartialChart_inverse x d n hn p _ hzbase]
    exact (extChartAt IE p.val).right_inv
      (actualBoundaryPartialChart_target_insert x d n hn p _ hzbase)
  have henc : boundaryTimeEncode4
      (extChartAt IE p.val (bc.symm (tangentialProjectCLM4 z)).val) (z.ofLp 0) = z := by
    rw [hbase]
    exact tangentNormalSplit4.symm_apply_apply z
  have hzsrc : z ∈ K.chart.source ∩ positiveHalf4 := by
    have hz0 := K.encode_mem (bc.symm (tangentialProjectCLM4 z)).val
      ⟨hzdomain,(bc.symm (tangentialProjectCLM4 z)).property⟩ (z.ofLp 0) hzt
    rw [henc] at hz0
    exact hz0
  have hproj : projection B q = γ ((bc.symm u.1).val,u.2) :=
    (congrArg (projection B) ((c.left_inv hq).symm.trans hcopy)).trans rfl
  refine ⟨hut,hεt.1,hzsrc,?_⟩
  rw [hproj]
  have hval := actualCollarFullCoordinateMap_readback x d n hn p γ
    K.toOrientedLocalBoundaryFlowChart.toLocalBoundaryFlowChart z hzbase hzdomain hzt
  change extChartAt IE p.val (γ ((bc.symm (tangentialProjectCLM4 z)).val,z.ofLp 0)) =
    K.chart z at hval
  rw [htan,htime] at hval
  exact hval

#print axioms actualAD04_firstCopySeamClosedHalfspace

end KnotHolonomy.ContractRevision20261117.SourceForward0306
