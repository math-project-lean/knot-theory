import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I10Coherence
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02Order
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeHigherWeakAction
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion NativeTargetJets
open NativeSobolevInclusions NativePhysicalWeakAction NativeCompactTestStages
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ) (μ : ι → Measure A.Model)
  [∀a,IsFiniteMeasureOnCompacts (μ a)]
  (hA : ∀i,ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀i,ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hc : ∀a,Continuous (cutoff a)) (hcompact : ∀a,HasCompactSupport (cutoff a))
  (hsub : ∀a,tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀a,ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀a x,0 ≤ cutoff a x) (hden : ∀a,∀x ∈ A.domain (chart a),0 ≤ density a x)

/-- Exact commutation of actual native test-stage actions with order
truncation. This does not assert the absent native derivative IBP injection. -/
theorem sourceHigherWeakStageAction_order_compat
    (R1 : NativeOrderedTensorData A V B 1) (m n : ℕ) (hmn : m ≤ n)
    (i : A.Chart) (K : Set A.Model) (u : nativeSourceSobolev R1 C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    sourceHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 n i K u =
      sourceHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 m i K
        (nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 m n hmn u) := by
  unfold sourceHigherWeakStageAction
  congr 1
  exact congrArg (fun L => L u) (nativeSourceOrderMap_trans C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 0 m n (Nat.zero_le m) hmn).symm

theorem targetHigherWeakStageAction_order_compat
    (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (m n : ℕ) (hmn : m ≤ n) (i : A.Chart) (K : Set A.Model)
    (u : genuineTargetSobolev R0 Ra R2 H C g n chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    targetHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H n i K u =
      targetHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m i K
        (genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m n hmn u) := by
  unfold targetHigherWeakStageAction
  congr 1
  exact congrArg (fun L => L u) (genuineTargetOrderMap_trans C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H 0 m n (Nat.zero_le m) hmn).symm

end NativeHigherWeakAction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeHigherWeakAction.sourceHigherWeakStageAction_order_compat
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeHigherWeakAction.targetHigherWeakStageAction_order_compat
