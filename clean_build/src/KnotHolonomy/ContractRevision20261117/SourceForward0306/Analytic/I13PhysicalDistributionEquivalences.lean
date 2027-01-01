import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I13ActualStageContinuity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02PhysicalDistributionEmbedding
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
open NativePhysicalWeakAction NativeCompactTestStages
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (R1 : NativeOrderedTensorData A V B 1) (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
def sourceDistMul (w : BaseWeight A) (T : SourceNativeDistributions R1) : SourceNativeDistributions R1 := by
  refine ⟨T.val.comp (coreEquiv R1.toNativeLinearTransport w).toLinearMap,?_⟩
  intro i K hK hU
  letI := actualSourceStageTopology R1 i K hK hU
  exact (T.property i K hK hU).comp (chartWeight_continuous w R1 i K hK hU)
def sourceDistEquiv (w : BaseWeight A) : SourceNativeDistributions R1 ≃ SourceNativeDistributions R1 where
  toFun := sourceDistMul R1 w
  invFun := sourceDistMul R1 (reciprocal w)
  left_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro s
    exact congrArg T.val ((coreEquiv R1.toNativeLinearTransport w).apply_symm_apply s)
  right_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro s
    exact congrArg T.val ((coreEquiv R1.toNativeLinearTransport w).symm_apply_apply s)
local instance sdDistBase (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V) : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
def targetDistMul (w : BaseWeight A) (T : TargetNativeDistributions R0 Ra R2 H) : TargetNativeDistributions R0 Ra R2 H := by
  refine ⟨T.val.comp (targetEquiv R0 Ra H w).toLinearMap,?_⟩
  intro i K hK hU
  letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
  exact (T.property i K hK hU).comp (targetWeight_continuous w R0 Ra R2 H i K hK hU)
def targetDistEquiv (w : BaseWeight A) : TargetNativeDistributions R0 Ra R2 H ≃ TargetNativeDistributions R0 Ra R2 H where
  toFun := targetDistMul R0 Ra R2 H w
  invFun := targetDistMul R0 Ra R2 H (reciprocal w)
  left_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro s
    exact congrArg T.val ((targetEquiv R0 Ra H w).apply_symm_apply s)
  right_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro s
    exact congrArg T.val ((targetEquiv R0 Ra H w).symm_apply_apply s)
#print axioms sourceDistEquiv
#print axioms targetDistEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
