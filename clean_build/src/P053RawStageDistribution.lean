import P053RawStageNorm
import I13OriginalGlobalTransport

/-! Original native distributions for the raw global physical L² norm.
All compact test stages use the original coefficient seminorm topology.
Normalization is an explicit positive-measure scalar, independent of the
test stage. No bounded realization is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePhysicalWeakAction NativeCompactTestStages NativePositiveWeights

namespace P053.RawStageDistribution
universe u v

section Scaling
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  (F : PreInnerProductSpace.Core ℝ E) (r : ℝ≥0∞)

theorem scaled_core_norm (a : E) :
    ‖coreInsertion (P053.PhysicalQuotientPairing.scalePullback r F LinearMap.id) a‖ =
      Real.sqrt r.toReal * ‖coreInsertion F a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,coreInsertion_norm_sq,coreInsertion_norm_sq]
  rfl
end Scaling

variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
  (L : P053.RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

section Ordered
variable {q : ℕ} (R : NativeOrderedTensorData A V B q)

def orderedForm (r : ℝ≥0∞) (m : ℕ) : PreInnerProductSpace.Core ℝ
    (NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport) :=
  P053.PhysicalQuotientPairing.scalePullback r
    (P053.RawAtlasScalarDescent.globalFiniteJetPreInner (R := R) L C g hA hΓ hCov m μ) LinearMap.id

theorem ordered_stage_norm_bound (r : ℝ≥0∞) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) (c : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : nativeChartStage R.toNativeLinearTransport i K,
      ‖coreInsertion (orderedForm L C g hA hΓ hCov μ R r 0) (c • s.val)‖ ≤
        D * stageSize R i K hK hU c s := by
  obtain ⟨D,hD,hb⟩ := P053.RawStageNorm.global_stage_norm_bound R g L C hA hΓ hCov μ i K hK hU c
  refine ⟨Real.sqrt r.toReal * D,mul_nonneg (Real.sqrt_nonneg _) hD,?_⟩
  intro s
  rw [orderedForm,scaled_core_norm]
  exact (mul_le_mul_of_nonneg_left (hb s) (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm
end Ordered

section Source
variable (R1 : NativeOrderedTensorData A V B 1) (r : ℝ≥0∞)
local notation "SForm" => orderedForm L C g hA hΓ hCov μ R1 r 0

theorem sourceCompleted_continuous (u : completedCore SForm)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous ((weakCoreAction SForm u).comp
      (nativeChartStage R1.toNativeLinearTransport i K).subtype) := by
  letI := actualSourceStageTopology R1 i K hK hU
  obtain ⟨D,hD,hb⟩ := ordered_stage_norm_bound L C g hA hΓ hCov μ R1 r i K hK hU 1
  apply finiteProbe_continuous (actualSourceSeminormFamily R1 i K hK hU)
    (actualSourceStage_withSeminorms R1 i K hK hU)
    ((weakCoreAction SForm u).comp (nativeChartStage R1.toNativeLinearTransport i K).subtype)
    (fun a : Fin 1 → Fin A.dimension => (0,a 0))
    (‖u‖ * D) (mul_nonneg (norm_nonneg u) hD)
  intro s
  have h := hb s
  rw [one_smul,sourceStageSize_probes i K hK hU R1 s] at h
  exact (weakCoreAction_cauchySchwarz SForm u s.val).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg u)).trans_eq (mul_assoc _ _ _).symm)

def sourceDistribution : completedCore SForm ↪ SourceNativeDistributions R1 where
  toFun u := ⟨weakCoreAction SForm u,
    fun i K hK hU => sourceCompleted_continuous L C g hA hΓ hCov μ R1 r u i K hK hU⟩
  inj' _ _ h := weakCoreAction_injective _ (congrArg Subtype.val h)

def weightedSourceDistribution (w : BaseWeight A) (u : completedCore SForm) :
    SourceNativeDistributions R1 :=
  sourceDistEquiv R1 w (sourceDistribution L C g hA hΓ hCov μ R1 r u)

theorem weightedSource_read (w : BaseWeight A) (u : completedCore SForm)
    (t : ActualNativeCores.Source A V B R1) :
    (weightedSourceDistribution L C g hA hΓ hCov μ R1 r w u).val t =
      inner ℝ u (coreInsertion SForm (coreEquiv R1.toNativeLinearTransport w t)) := rfl
end Source

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (r : ℝ≥0∞)
local notation "SForm" => orderedForm L C g hA hΓ hCov μ R0 r 0
local notation "DForm" => orderedForm L C g hA hΓ hCov μ R2 r 0

local instance selfDualBaseAddComm : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
local instance targetTestAddComm (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (actualTargetTestStage R0 Ra H i K) := inferInstance
local instance targetBaseAddComm : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) := inferInstance

def targetForm (m : ℕ) :
    PreInnerProductSpace.Core ℝ (ActualNativeCores.Target A V B Ra H R0) :=
  genuineProductPreInner (orderedForm L C g hA hΓ hCov μ R0 r m)
    (pullbackPreInner (orderedForm L C g hA hΓ hCov μ R2 r m)
      ((alternatingCoreToOrdered Ra R2).comp (ActualNativeCores.selfDualSubmodule A V B Ra H).subtype))
local notation "GForm" => targetForm L C g hA hΓ hCov μ R0 Ra R2 H r 0

theorem targetStage_norm_split (i : A.Chart) (K : Set A.Model)
    (s : actualTargetTestStage R0 Ra H i K) :
    ‖coreInsertion GForm (targetStageInsertion R0 Ra H i K s)‖ ≤
      ‖coreInsertion SForm s.1.val‖ +
      ‖coreInsertion DForm ((Real.sqrt 2)⁻¹ • (selfDualStageToOrdered Ra R2 H i K s.2).val)‖ := by
  let z := (selfDualStageToOrdered Ra R2 H i K s.2).val
  have hx := coreInsertion_norm_sq SForm s.1.val
  have hy := coreInsertion_norm_sq DForm ((Real.sqrt 2)⁻¹ • z)
  change ‖coreInsertion DForm ((Real.sqrt 2)⁻¹ • z)‖^2 =
    (DForm).inner ((Real.sqrt 2)⁻¹ • z) ((Real.sqrt 2)⁻¹ • z) at hy
  rw [preInner_smul_self (DForm) (Real.sqrt 2)⁻¹ z,
    inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hy
  have hz := coreInsertion_norm_sq GForm (targetStageInsertion R0 Ra H i K s)
  change ‖coreInsertion GForm (targetStageInsertion R0 Ra H i K s)‖^2 =
    (SForm).inner s.1.val s.1.val + (1/2 : ℝ) * (DForm).inner z z at hz
  have hn1 := norm_nonneg (coreInsertion SForm s.1.val)
  have hn2 := norm_nonneg (coreInsertion DForm ((Real.sqrt 2)⁻¹ • z))
  have hn := norm_nonneg (coreInsertion GForm (targetStageInsertion R0 Ra H i K s))
  change _ ≤ ‖coreInsertion SForm s.1.val‖ + ‖coreInsertion DForm ((Real.sqrt 2)⁻¹ • z)‖
  nlinarith [mul_nonneg hn1 hn2]

theorem targetCompleted_continuous (u : completedCore GForm)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous ((weakCoreAction GForm u).comp (targetStageInsertion R0 Ra H i K)) := by
  letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
  obtain ⟨D,hD,hb⟩ := ordered_stage_norm_bound L C g hA hΓ hCov μ R0 r i K hK hU 1
  obtain ⟨E,hE,he⟩ := ordered_stage_norm_bound L C g hA hΓ hCov μ R2 r i K hK hU (Real.sqrt 2)⁻¹
  apply finiteProbe_continuous (actualTargetSeminormFamily R0 Ra R2 H i K hK hU)
    (actualTargetStage_withSeminorms R0 Ra R2 H i K hK hU)
    ((weakCoreAction GForm u).comp (targetStageInsertion R0 Ra H i K))
    (fun a => (0,a)) (‖u‖ * max D E)
    (mul_nonneg (norm_nonneg u) (hD.trans (le_max_left D E)))
  intro s
  have hs := hb s.1
  rw [one_smul] at hs
  have ht := he (selfDualStageToOrdered Ra R2 H i K s.2)
  have h1 := hs.trans (mul_le_mul_of_nonneg_right (le_max_left D E) (stageSize_nonneg R0 i K hK hU 1 s.1))
  have h2 := ht.trans (mul_le_mul_of_nonneg_right (le_max_right D E)
    (stageSize_nonneg R2 i K hK hU (Real.sqrt 2)⁻¹ (selfDualStageToOrdered Ra R2 H i K s.2)))
  have hz := (targetStage_norm_split L C g hA hΓ hCov μ R0 Ra R2 H r i K s).trans (add_le_add h1 h2)
  rw [← mul_add,scalarStageSize_probes i K hK hU R0 Ra R2 H s,
    sdStageSize_probes i K hK hU R0 Ra R2 H s] at hz
  rw [Fintype.sum_sum_type,Fintype.sum_unique,mul_assoc]
  exact (weakCoreAction_cauchySchwarz GForm u (targetStageInsertion R0 Ra H i K s)).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg u))

def targetDistribution : completedCore GForm ↪ TargetNativeDistributions R0 Ra R2 H where
  toFun u := ⟨weakCoreAction GForm u,
    fun i K hK hU => targetCompleted_continuous L C g hA hΓ hCov μ R0 Ra R2 H r u i K hK hU⟩
  inj' _ _ h := weakCoreAction_injective _ (congrArg Subtype.val h)

def weightedTargetDistribution (w : BaseWeight A) (u : completedCore GForm) :
    TargetNativeDistributions R0 Ra R2 H :=
  targetDistEquiv R0 Ra R2 H w (targetDistribution L C g hA hΓ hCov μ R0 Ra R2 H r u)
end Target

#print axioms ordered_stage_norm_bound
#print axioms sourceDistribution
#print axioms weightedSource_read
#print axioms targetDistribution
#print axioms weightedTargetDistribution
end P053.RawStageDistribution
