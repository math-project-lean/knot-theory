import GeometryLocalizedCompletion

/-! Restrict a fixed original order map to the closures of the same dense
compact-stage insertions. All topology is proved before actual geometry is
specialized. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
open Set Function
open scoped Topology
namespace P038.LocalizedOrderMap
open P038.LocalizedCompletion
universe u v w
variable {W : Type u} [AddCommGroup W] [Module ℝ W]
  {H0 : Type v} [NormedAddCommGroup H0] [NormedSpace ℝ H0] [CompleteSpace H0]
  {H1 : Type w} [NormedAddCommGroup H1] [NormedSpace ℝ H1] [CompleteSpace H1]
  (J0 : W →ₗ[ℝ] H0) (J1 : W →ₗ[ℝ] H1) (D : H1 →L[ℝ] H0)
  (hD : ∀ s, D (J1 s) = J0 s)

include hD in
theorem mapStage_mem (u : closedStage J1) : D u.val ∈ closedStage J0 := by
  refine DenseRange.induction_on (stageInsertion_dense J1)
    (p := fun v => D v.val ∈ closedStage J0) u ?_ ?_
  · exact J0.range.isClosed_topologicalClosure.preimage (D.continuous.comp continuous_subtype_val)
  · intro s
    change D (J1 s) ∈ closedStage J0
    rw [hD s]
    exact J0.range.le_topologicalClosure (J0.mem_range_self s)

def restrict : closedStage J1 →L[ℝ] closedStage J0 :=
  (D.comp (closedStage J1).subtypeL).codRestrict (closedStage J0) (mapStage_mem J0 J1 D hD)

@[simp] theorem restrict_value (u : closedStage J1) :
    (restrict J0 J1 D hD u).val = D u.val := rfl

@[simp] theorem restrict_core (s : W) :
    restrict J0 J1 D hD (stageInsertion J1 s) = stageInsertion J0 s := by
  apply Subtype.ext
  exact hD s

#print axioms restrict_core
end P038.LocalizedOrderMap
