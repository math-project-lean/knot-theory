import GeometryRawChartCore
import GeometryChartMatrixTransport
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeWeakJetFaithfulness
namespace P038.RawChartReadback
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Adj : NativeAdjointData A V} {q r t : ℕ} (Rq : NativeOrderedTensorData A V Adj q)
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (L : NativeOrdered A.dimension q (V i) ≃L[ℝ] NativeE r)
  (c : P038.Cutoffs.NativeCutoff A i K)
  (G : A.Model → NativeOrdered A.dimension q (V i) →L[ℝ] NativeE t)
  (hG : ContDiffOn ℝ ∞ G (A.domain i))

/-- Same native field readback after actual E12 finite Leibniz multiplication. -/
theorem physical_core_zero_ae (m : ℕ) (s : P038.RawChartCore.Stage Rq i K) :
    (fun x => completedWeakSlot A.dimension t m (zeroJetIndex A.dimension m)
      (P038.ChartMatrixTransport.multiplier c (fun z => (G z).comp L.symm.toContinuousLinearMap)
        (hG.clm_comp contDiffOn_const) m (P038.RawChartCore.graph Rq i K hK hKU L m s)) x) =ᵐ[volume]
      (fun x => G x (s.val.val i x)) := by
  have h1 := P038.ChartMatrixTransport.multiplier_zero_ae c
    (fun z => (G z).comp L.symm.toContinuousLinearMap) (hG.clm_comp contDiffOn_const) m
    (P038.RawChartCore.graph Rq i K hK hKU L m s)
  have h2 := P038.RawChartCore.graph_zero_ae Rq i K hK hKU L m s
  filter_upwards [h1,h2] with x h1x h2x
  rw [h1x,h2x]
  change c.value x • G x (L.symm (L (s.val.val i x))) = _
  rw [L.symm_apply_apply]
  by_cases hx : x ∈ K
  · rw [c.one x (c.contains hx),one_smul]
  · rw [s.property.1 x hx,map_zero,smul_zero]
end P038.RawChartReadback
