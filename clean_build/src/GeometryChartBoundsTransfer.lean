import GeometryChartMatrixTransport
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 450000
open Set Function
open scoped ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactMultipliers
namespace P038.ChartBoundsTransfer
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {i : A.Chart} {K : Set A.Model} {r t m : ℕ}
  {E : Type v} [AddCommGroup E] [Module ℝ E]
  {H : Type w} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Transfer already proved native two-sided bounds through the explicit
E12 matrix maps. The inverse is the proved literal inverse on the same core. -/
theorem two_sided (J : E →ₗ[ℝ] H) (T : E →ₗ[ℝ] SchwartzGraphCompletion A.dimension r m)
    (c : P038.Cutoffs.NativeCutoff A i K)
    (R : A.Model → NativeE r →L[ℝ] NativeE t)
    (S : A.Model → NativeE t →L[ℝ] NativeE r)
    (hR : ContDiffOn ℝ ∞ R (A.domain i)) (hS : ContDiffOn ℝ ∞ S (A.domain i))
    (hb : ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s : E, ‖T s‖ ≤ F*‖J s‖ ∧ ‖J s‖ ≤ G*‖T s‖)
    (hi : ∀ s : E, P038.ChartMatrixTransport.multiplier c S hS m
      (P038.ChartMatrixTransport.multiplier c R hR m (T s)) = T s) :
    ∃ F G : ℝ, 0 ≤ F ∧ 0 ≤ G ∧ ∀ s : E,
      ‖P038.ChartMatrixTransport.weightedCore T c R hR s‖ ≤ F*‖J s‖ ∧
      ‖J s‖ ≤ G*‖P038.ChartMatrixTransport.weightedCore T c R hR s‖ := by
  obtain ⟨F,G,hF,hG,hbound⟩ := hb
  refine ⟨P038.ChartMatrixTransport.budget c R hR m*F,
    G*P038.ChartMatrixTransport.budget c S hS m,
    mul_nonneg (P038.ChartMatrixTransport.budget_nonneg c R hR m) hF.le,
    mul_nonneg hG.le (P038.ChartMatrixTransport.budget_nonneg c S hS m),?_⟩
  intro s
  exact ⟨P038.ChartMatrixTransport.weightedCore_forward J T c R hR F (fun a => (hbound a).1) s,
    P038.ChartMatrixTransport.weightedCore_reverse J T c R S hR hS G hG.le (fun a => (hbound a).2) hi s⟩

section Completion
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def fromBounds (J : E →ₗ[ℝ] H) (T : E →ₗ[ℝ] Y)
    (hb : ∃ F G : ℝ, 0 ≤ F ∧ 0 ≤ G ∧ ∀ s : E, ‖T s‖ ≤ F*‖J s‖ ∧ ‖J s‖ ≤ G*‖T s‖) :
    P038.LocalizedCompletion.closedStage J ≃L[ℝ] P038.LocalizedCompletion.closedStage T :=
  P038.LocalizedCompletion.equivalence J T hb.choose hb.choose_spec.choose
    (fun s => (hb.choose_spec.choose_spec.2.2 s).1) (fun s => (hb.choose_spec.choose_spec.2.2 s).2)

@[simp] theorem fromBounds_core (J : E →ₗ[ℝ] H) (T : E →ₗ[ℝ] Y)
    (hb : ∃ F G : ℝ, 0 ≤ F ∧ 0 ≤ G ∧ ∀ s : E, ‖T s‖ ≤ F*‖J s‖ ∧ ‖J s‖ ≤ G*‖T s‖)
    (s : E) : fromBounds J T hb (P038.LocalizedCompletion.stageInsertion J s) =
      P038.LocalizedCompletion.stageInsertion T s :=
  P038.LocalizedCompletion.equivalence_core ..
end Completion
end P038.ChartBoundsTransfer
