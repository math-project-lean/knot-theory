import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarChartConjugacy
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



theorem actualBoundaryChangeFull_hasFDerivAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn) (z : EuclideanSpace ℝ (Fin 4))
    (hz : tangentialProjectCLM4 z ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn k)).source) :
    let B := (actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn k)
    HasFDerivAt (actualBoundaryChangeFull x d n hn p k)
      (tangentNormalSplit4.symm.toContinuousLinearMap.comp
        (((fderiv ℝ B (tangentialProjectCLM4 z)).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
          tangentNormalSplit4.toContinuousLinearMap)) z := by
  let B := (actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn k)
  have hd : DifferentiableAt ℝ B (tangentialProjectCLM4 z) :=
    ((actualBoundaryPartialChart_transition_smooth x d n hn p k _ hz).contDiffAt
      (B.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hp := HasFDerivAt.prodMap (tangentNormalSplit4 z) hd.hasFDerivAt
    (hasFDerivAt_id (z.ofLp 0))
  exact tangentNormalSplit4.symm.toContinuousLinearMap.hasFDerivAt.comp z
    (hp.comp z tangentNormalSplit4.toContinuousLinearMap.hasFDerivAt)

theorem actualBoundaryChangeFull_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn) (z : EuclideanSpace ℝ (Fin 4))
    (hz : tangentialProjectCLM4 z ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn k)).source) :
    (fderiv ℝ (actualBoundaryChangeFull x d n hn p k) z).toLinearMap.det =
      (fderiv ℝ ((actualBoundaryPartialChart x d n hn p).symm.trans
        (actualBoundaryPartialChart x d n hn k)) (tangentialProjectCLM4 z)).toLinearMap.det := by
  rw [(actualBoundaryChangeFull_hasFDerivAt x d n hn p k z hz).fderiv]
  let L := (fderiv ℝ ((actualBoundaryPartialChart x d n hn p).symm.trans
    (actualBoundaryPartialChart x d n hn k)) (tangentialProjectCLM4 z)).toLinearMap.prodMap
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hc := LinearMap.det_conj L tangentNormalSplit4.symm.toLinearEquiv
  change (tangentNormalSplit4.symm.toLinearEquiv.toLinearMap.comp
    (L.comp tangentNormalSplit4.toLinearEquiv.toLinearMap)).det = _
  exact hc.trans (by simp [L,LinearMap.det_prodMap,LinearMap.det_id])

#print axioms actualBoundaryChangeFull_hasFDerivAt
#print axioms actualBoundaryChangeFull_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
