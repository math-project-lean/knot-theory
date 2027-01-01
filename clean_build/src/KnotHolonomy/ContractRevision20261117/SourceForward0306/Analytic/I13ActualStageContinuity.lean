import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I13NativeStageMultiplier
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.GenuineTargetWeightedAction
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
open NativeCompactTestStages NativeExteriorJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (w : BaseWeight A) (R1 : NativeOrderedTensorData A V B 1)
variable (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
variable (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i)
theorem chartWeight_continuous :
    letI := actualSourceStageTopology R1 i K hK hU
    Continuous (chartWeightMap R1.toNativeLinearTransport w i K) := by
  letI := actualSourceStageTopology R1 i K hK hU
  have ht := actualSourceStage_withSeminorms R1 i K hK hU
  apply ht.continuous_of_isBounded ht
  intro p
  obtain ⟨D,hD,hb⟩ := coefficientWeight_bound R1 w i K hK hU p.1
  refine ⟨{p},⟨D,hD⟩,?_⟩
  simp only [Finset.sup_singleton]
  exact fun s => hb _ _ s

local instance sdBase (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V) : AddCommGroup (ActualNativeCores.SelfDual A V B Ra H) := inferInstance
def sdStageWeight : selfDualChartStage Ra H i K →ₗ[ℝ] selfDualChartStage Ra H i K where
  toFun s := by
    refine ⟨sdEquiv Ra H w s.val,?_,?_⟩
    · intro x hx
      change w.val _ • s.val.val.val i x = 0
      rw [s.property.1 x hx,smul_zero]
    · intro j y hy h
      change w.val _ • s.val.val.val j y = 0
      rw [s.property.2 j y hy h,smul_zero]
  map_add' s t := Subtype.ext ((sdEquiv Ra H w).map_add _ _)
  map_smul' c s := Subtype.ext ((sdEquiv Ra H w).map_smul _ _)

def targetStageWeight := (chartWeightMap R0.toNativeLinearTransport w i K).prodMap (sdStageWeight w Ra H i K)
theorem targetWeight_continuous :
    letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
    Continuous (targetStageWeight w R0 Ra H i K) := by
  letI := actualTargetStageTopology R0 Ra R2 H i K hK hU
  have ht := actualTargetStage_withSeminorms R0 Ra R2 H i K hK hU
  apply ht.continuous_of_isBounded ht
  rintro ⟨N,slot⟩
  cases slot with
  | inl j =>
    obtain ⟨D,hD,hb⟩ := coefficientWeight_bound R0 w i K hK hU N
    refine ⟨{(N,Sum.inl j)},⟨D,hD⟩,?_⟩
    simp only [Finset.sup_singleton]
    exact fun s => hb _ _ s.1
  | inr a =>
    obtain ⟨D,hD,hb⟩ := coefficientWeight_bound R2 w i K hK hU N
    refine ⟨{(N,Sum.inr a)},⟨D,hD⟩,?_⟩
    simp only [Finset.sup_singleton]
    exact fun s => hb _ _ (selfDualStageToOrdered Ra R2 H i K s.2)
#print axioms chartWeight_continuous
#print axioms targetWeight_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
