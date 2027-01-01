import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09TangentialTraceCoefficient
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)

theorem filledNormal_zero_iff_actualBoundary (p q : Fc) :
    letI := capFilledChartedSpace x d n hn
    q ∈ (extChartAt IF p).source →
    ((extChartAt IF p q).ofLp 0 = 0 ↔ q ∈ actualBoundary x d n hn) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let e := chartAt (EuclideanHalfSpace 4) p
  intro hq
  have hs : q ∈ e.source := by
    simpa only [extChartAt_source] using hq
  constructor
  · intro hzero
    by_contra hb
    have hI : (IF).IsInteriorPoint q := by
      by_contra h
      exact hb ((actualBoundary_model_readback x d n hn q).mpr
        ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint q).mpr h))
    have hi := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := IF) (n := ∞)
      (by simp) (chart_mem_atlas (EuclideanHalfSpace 4) p) hs).mp hI
    have hx : extChartAt IF p q ∈ interior (range (IF)) :=
      interior_mono (extChartAt_target_subset_range p) hi
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hx
    exact (ne_of_gt hx) hzero
  · intro hb
    exact actualBoundary_normal_zero_in_chart x d n hn p q hb hs

theorem boundaryTarget_eq_insert_preimage (p : Bc) :
    letI := capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    (extChartAt IB p).target = tangentialInsertCLM4 ⁻¹' (extChartAt IF p.val).target := by
  letI := capFilledChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  let e := extChartAt IF p.val
  let b := actualBoundaryPartialChart x d n hn p
  have hbtarget : (extChartAt IB p).target = b.target := by
    rw [extChartAt_target]
    simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,preimage_id,range_id,inter_univ]
    rfl
  rw [hbtarget]
  ext u
  constructor
  · exact actualBoundaryPartialChart_target_insert x d n hn p u
  · intro hu
    let z := tangentialInsertCLM4 u
    let q := e.symm z
    have hsrc : q ∈ e.source := e.map_target hu
    have hz : (e q).ofLp 0 = 0 := by
      rw [e.right_inv hu]
      exact tangentialInsert4_zero u
    have hB := (filledNormal_zero_iff_actualBoundary x d n hn p.val q hsrc).mp hz
    let qb : Bc := ⟨q,hB⟩
    have hqsrc : qb ∈ b.source := by
      change qb ∈ (actualBoundaryPartialChart x d n hn p).source
      rw [actualBoundaryPartialChart_source]
      change q ∈ (chartAt (EuclideanHalfSpace 4) p.val).source
      change q ∈ (extChartAt IF p.val).source at hsrc
      rw [extChartAt_source] at hsrc
      exact hsrc
    have hcalc := actualBoundaryPartialChart_forward_insert x d n hn p qb hqsrc
    change tangentialInsertCLM4 (b qb) = e q at hcalc
    rw [e.right_inv hu] at hcalc
    have heq : b qb = u := by
      funext j
      have h := congrArg (fun w : E4 => w.ofLp j.succ) hcalc
      exact h
    rw [← heq]
    exact b.map_source hqsrc

#print axioms filledNormal_zero_iff_actualBoundary
#print axioms boundaryTarget_eq_insert_preimage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
