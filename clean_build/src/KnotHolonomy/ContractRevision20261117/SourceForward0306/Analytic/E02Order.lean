import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I10Native
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02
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

def sourceHigherWeakStageAction (R1 : NativeOrderedTensorData A V B 1) (m : ℕ)
    (i : A.Chart) (K : Set A.Model) (u : nativeSourceSobolev R1 C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    nativeChartStage R1.toNativeLinearTransport i K →ₗ[ℝ] ℝ :=
  sourceWeakStageAction R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K
    (nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 0 m (Nat.zero_le m) u)

theorem sourceHigherWeakStageAction_core (R1 : NativeOrderedTensorData A V B 1) (m : ℕ)
    (i : A.Chart) (K : Set A.Model) (t : ActualNativeCores.Source A V B R1)
    (s : nativeChartStage R1.toNativeLinearTransport i K) :
    sourceHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 m i K
      (nativeSourceCoreInsertion R1 C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden t) s =
      (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden).inner t s.val := by
  rw [sourceHigherWeakStageAction,nativeSourceOrderMap_core]
  exact sourceWeakStageAction_integral_readback R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K t s

def targetHigherWeakStageAction
    (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (m : ℕ) (i : A.Chart) (K : Set A.Model) (u : genuineTargetSobolev R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    actualTargetTestStage R0 Ra H i K →ₗ[ℝ] ℝ :=
  targetWeakStageAction R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K
    (genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H 0 m (Nat.zero_le m) u)

theorem targetHigherWeakStageAction_core
    (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (m : ℕ) (i : A.Chart) (K : Set A.Model) (t : ActualNativeCores.Target A V B Ra H R0)
    (s : actualTargetTestStage R0 Ra H i K) :
    targetHigherWeakStageAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m i K
      (genuineTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden t) s =
      (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden).inner t (targetStageInsertion R0 Ra H i K s) := by
  rw [targetHigherWeakStageAction,genuineTargetOrderMap_core]
  exact targetWeakStageAction_integral_readback R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K t s

end NativeHigherWeakAction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeHigherWeakAction.sourceHigherWeakStageAction_core
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeHigherWeakAction.targetHigherWeakStageAction_core
