import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02GlobalNativeStageNorm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02FiniteStageProbes
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativePhysicalWeakAction
open NativeCompactTestStages
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion NativeTargetJets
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
variable (L : NativeAtlasLaws A) (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i)
variable (R1 : NativeOrderedTensorData A V B 1)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 2000000
include L in
theorem sourceCompletedContinuous (u : nativeSourceH0 R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous (sourceWeakStageAction R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K u) := by
  letI := actualSourceStageTopology R1 i K hK hU
  obtain ⟨D,hD,hb⟩ := global_stage_coefficient_norm C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R1 L i K hK hU 1
  apply finiteProbe_continuous _ (actualSourceStage_withSeminorms R1 i K hK hU) _ (fun a : Fin 1 → Fin A.dimension => (0,a 0)) (‖u‖ * D) (mul_nonneg (norm_nonneg _) hD)
  intro s
  have h := hb s
  rw [one_smul,sourceStageSize_probes] at h
  exact (sourceWeakStageAction_cauchySchwarz R1 C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K u s).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg u)).trans_eq (mul_assoc _ _ _).symm)
variable (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)

local instance selfDualStageBaseAddComm (Ra : NativeAlternatingTensorData A V B 2)
    (H : NativeHodgeTwoData A V) : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) :=
  inferInstance

local instance targetTestStageAddComm (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (i : A.Chart) (K : Set A.Model) : AddCommGroup (actualTargetTestStage R0 Ra H i K) :=
  inferInstance


local notation "F0" => finiteNativeJetPreInner (Rq := R0) C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
local notation "F2" => finiteNativeJetPreInner (Rq := R2) C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
local notation "FT" => finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
theorem targetStageNorm_split (s : actualTargetTestStage R0 Ra H i K) :
  ‖coreInsertion FT (targetStageInsertion R0 Ra H i K s)‖ ≤ ‖coreInsertion F0 s.1.val‖ + ‖coreInsertion F2 ((Real.sqrt 2)⁻¹ • (selfDualStageToOrdered Ra R2 H i K s.2).val)‖ := by
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [add_sq]
  have he : ‖coreInsertion FT (targetStageInsertion R0 Ra H i K s)‖^2 = ‖coreInsertion F0 s.1.val‖^2 + ‖coreInsertion F2 ((Real.sqrt 2)⁻¹ • (selfDualStageToOrdered Ra R2 H i K s.2).val)‖^2 := by
    simp only [coreInsertion_norm_sq]
    change (FT).inner _ _ = (F0).inner _ _ + (F2).inner _ _
    rw [preInner_smul_self (F2) (Real.sqrt 2)⁻¹ (selfDualStageToOrdered Ra R2 H i K s.2).val]
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    change _ + (1/2 : ℝ)*_ = _ + (2:ℝ)⁻¹*_
    rw [one_div]
    rfl
  rw [he]
  nlinarith [mul_nonneg (norm_nonneg (coreInsertion F0 s.1.val)) (norm_nonneg (coreInsertion F2 ((Real.sqrt 2)⁻¹ • (selfDualStageToOrdered Ra R2 H i K s.2).val)))]
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 2000000
include L in
theorem targetCompletedContinuous (u : genuineTargetH0 R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous (targetWeakStageAction R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K u) := by
  letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
  obtain ⟨D,hD,hb⟩ := global_stage_coefficient_norm C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 L i K hK hU 1
  obtain ⟨E,hE,he⟩ := global_stage_coefficient_norm C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R2 L i K hK hU (Real.sqrt 2)⁻¹
  apply finiteProbe_continuous _ (actualTargetStage_withSeminorms R0 Ra R2 H i K hK hU) _ (fun a : Unit ⊕ (Fin 2 → Fin A.dimension) => (0,a)) (‖u‖ * max D E) (mul_nonneg (norm_nonneg _) (hD.trans (le_max_left _ _)))
  intro s
  have hs := hb s.1
  rw [one_smul] at hs
  have ht := he (selfDualStageToOrdered Ra R2 H i K s.2)
  have h1 := hs.trans (mul_le_mul_of_nonneg_right (le_max_left D E) (stageSize_nonneg R0 i K hK hU 1 s.1))
  have h2 := ht.trans (mul_le_mul_of_nonneg_right (le_max_right D E) (stageSize_nonneg R2 i K hK hU _ _))
  have hz := (targetStageNorm_split C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K R0 Ra R2 H s).trans (add_le_add h1 h2)
  rw [← mul_add, scalarStageSize_probes, sdStageSize_probes] at hz
  rw [Fintype.sum_sum_type,Fintype.sum_unique,mul_assoc]
  exact (targetWeakStageAction_cauchySchwarz R0 Ra R2 H C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden i K u s).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg u))
#print axioms targetCompletedContinuous
#print axioms sourceCompletedContinuous
#print axioms targetStageNorm_split
end NativePhysicalWeakAction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
