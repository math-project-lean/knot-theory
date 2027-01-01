import GeometryTargetChartCore
import GeometryChartMatrixTransport
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 350000
open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness
namespace P038.TargetChartReadback
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Adj : NativeAdjointData A V}
  (R0 : NativeOrderedTensorData A V Adj 0) (Ra : NativeAlternatingTensorData A V Adj 2)
  (R2 : NativeOrderedTensorData A V Adj 2) (H : NativeHodgeTwoData A V)
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  {r t : ℕ} (L : P038.TargetCoefficientEnergy.Fibre A.dimension (V i) ≃L[ℝ] NativeE r)
  (c : P038.Cutoffs.NativeCutoff A i K)
  (G : A.Model → NativeE r →L[ℝ] NativeE t) (hG : ContDiffOn ℝ ∞ G (A.domain i))

theorem physical_core_zero_ae (m : ℕ) (s : P038.TargetChartCore.Stage R0 Ra R2 H i K) :
    (fun x => completedWeakSlot A.dimension t m (zeroJetIndex A.dimension m)
      (P038.ChartMatrixTransport.multiplier c G hG m
        (P038.TargetChartCore.graph R0 Ra R2 H i K hK hKU L m s)) x) =ᵐ[volume]
      (fun x => G x (L (P038.TargetChartCore.nativeField R0 Ra R2 H i K s x))) := by
  have h1 := P038.ChartMatrixTransport.multiplier_zero_ae c G hG m
    (P038.TargetChartCore.graph R0 Ra R2 H i K hK hKU L m s)
  have h2 := P038.TargetChartCore.graph_zero_ae R0 Ra R2 H i K hK hKU L m s
  filter_upwards [h1,h2] with x h1x h2x
  rw [h1x,h2x]
  change c.value x • G x (L (P038.TargetChartCore.nativeField R0 Ra R2 H i K s x)) = _
  by_cases hx : x ∈ K
  · rw [c.one x (c.contains hx),one_smul]
  · rw [P038.TargetChartCore.nativeField_zero_outside R0 Ra R2 H i K s x hx,map_zero,map_zero,smul_zero]
end P038.TargetChartReadback
