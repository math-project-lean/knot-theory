import GeometryRawChartReadback
import GeometryTargetChartReadback
import GeometryStageInstances
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 250000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers
namespace P038.RawPhysicalSchwartz
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Adj : NativeAdjointData A V} {q r t : ℕ} (Rq : NativeOrderedTensorData A V Adj q)
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (L : NativeOrdered A.dimension q (V i) ≃L[ℝ] NativeE r)
  (c : P038.Cutoffs.NativeCutoff A i K)
  (G : A.Model → NativeOrdered A.dimension q (V i) →L[ℝ] NativeE t)
  (hG : ContDiffOn ℝ ∞ G (A.domain i))
local notation "R" => (fun z => (G z).comp L.symm.toContinuousLinearMap)
local notation "hR" => hG.clm_comp contDiffOn_const

def field (s : RawChartCore.Stage Rq i K) : SchwartzMap A.Model (NativeE t) :=
  NegativeMatrixMultiplier.smoothProduct (ChartMatrixTransport.matrix c R)
    (ChartMatrixTransport.matrix_smooth c R hR) c.carrier c.compact_carrier
    (ChartMatrixTransport.matrix_support c R) (RawChartCore.schwartz Rq i K hK hKU L s)

@[simp] theorem field_apply (s : RawChartCore.Stage Rq i K) (z : A.Model) :
    field Rq i K hK hKU L c G hG s z = G z (s.val.val i z) := by
  change c.value z • G z (L.symm (L (s.val.val i z))) = _
  rw [L.symm_apply_apply]
  by_cases hz : z ∈ K
  · rw [c.one z (c.contains hz),one_smul]
  · rw [s.property.1 z hz,map_zero,smul_zero]

theorem field_zero_outside (s : RawChartCore.Stage Rq i K) (z : A.Model) (hz : z ∉ K) :
    field Rq i K hK hKU L c G hG s z = 0 := by
  rw [field_apply,s.property.1 z hz,map_zero]

/-- One actual Schwartz field supplies all original finite Sobolev orders. -/
theorem original_graph (m : ℕ) (s : RawChartCore.Stage Rq i K) :
    ChartMatrixTransport.multiplier c R hR m (RawChartCore.graph Rq i K hK hKU L m s) =
      ((show SchwartzGraphCore A.dimension t m from field Rq i K hK hKU L c G hG s) :
        SchwartzGraphCompletion A.dimension t m) :=
  NegativeMatrixMultiplier.completedCompactMatrix_smoothCore
    (ChartMatrixTransport.matrix c R) (ChartMatrixTransport.matrix_smooth c R hR)
    c.carrier c.compact_carrier (ChartMatrixTransport.matrix_support c R)
    (RawChartCore.schwartz Rq i K hK hKU L s)
end P038.RawPhysicalSchwartz

namespace P038.TargetPhysicalSchwartz
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Adj : NativeAdjointData A V}
  (R0 : NativeOrderedTensorData A V Adj 0) (Ra : NativeAlternatingTensorData A V Adj 2)
  (R2 : NativeOrderedTensorData A V Adj 2) (H : NativeHodgeTwoData A V)
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  {r t : ℕ} (L : TargetCoefficientEnergy.Fibre A.dimension (V i) ≃L[ℝ] NativeE r)
  (c : P038.Cutoffs.NativeCutoff A i K)
  (G : A.Model → NativeE r →L[ℝ] NativeE t) (hG : ContDiffOn ℝ ∞ G (A.domain i))
local instance : AddCommGroup (TargetChartCore.Stage R0 Ra R2 H i K) := StageInstances.targetAddGroup R0 Ra R2 H i K
local instance : Module ℝ (TargetChartCore.Stage R0 Ra R2 H i K) := StageInstances.targetModule R0 Ra R2 H i K

def field (s : TargetChartCore.Stage R0 Ra R2 H i K) : SchwartzMap A.Model (NativeE t) :=
  NegativeMatrixMultiplier.smoothProduct (ChartMatrixTransport.matrix c G)
    (ChartMatrixTransport.matrix_smooth c G hG) c.carrier c.compact_carrier
    (ChartMatrixTransport.matrix_support c G) (TargetChartCore.schwartz R0 Ra R2 H i K hK hKU L s)

@[simp] theorem field_apply (s : TargetChartCore.Stage R0 Ra R2 H i K) (z : A.Model) :
    field R0 Ra R2 H i K hK hKU L c G hG s z = G z (L (TargetChartCore.nativeField R0 Ra R2 H i K s z)) := by
  change c.value z • G z (L (TargetChartCore.nativeField R0 Ra R2 H i K s z)) = _
  by_cases hz : z ∈ K
  · rw [c.one z (c.contains hz),one_smul]
  · rw [TargetChartCore.nativeField_zero_outside R0 Ra R2 H i K s z hz,map_zero,map_zero,smul_zero]

theorem field_zero_outside (s : TargetChartCore.Stage R0 Ra R2 H i K) (z : A.Model) (hz : z ∉ K) :
    field R0 Ra R2 H i K hK hKU L c G hG s z = 0 := by
  rw [field_apply,TargetChartCore.nativeField_zero_outside R0 Ra R2 H i K s z hz,map_zero,map_zero]

theorem original_graph (m : ℕ) (s : TargetChartCore.Stage R0 Ra R2 H i K) :
    ChartMatrixTransport.multiplier c G hG m (TargetChartCore.graph R0 Ra R2 H i K hK hKU L m s) =
      ((show SchwartzGraphCore A.dimension t m from field R0 Ra R2 H i K hK hKU L c G hG s) :
        SchwartzGraphCompletion A.dimension t m) :=
  NegativeMatrixMultiplier.completedCompactMatrix_smoothCore
    (ChartMatrixTransport.matrix c G) (ChartMatrixTransport.matrix_smooth c G hG)
    c.carrier c.compact_carrier (ChartMatrixTransport.matrix_support c G)
    (TargetChartCore.schwartz R0 Ra R2 H i K hK hKU L s)
end P038.TargetPhysicalSchwartz
