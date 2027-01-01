import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I10
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeSobolevInclusions
open NativeFiniteJets NativeSobolevCompletion
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (lo hi : PreInnerProductSpace.Core ℝ E) (h : ∀x,lo.inner x x ≤ hi.inner x x)
include h in
theorem dominatedQuotient_norm (x : E) :
    ‖constructedQuotientLinearMap lo x‖ ≤ ‖constructedQuotientLinearMap hi x‖ := by
  have hh := h x
  rw [← constructedQuotientMap_norm_sq,← constructedQuotientMap_norm_sq] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

include h in
theorem dominatedQuotient_equal (x y : E)
    (he : constructedQuotientLinearMap hi x = constructedQuotientLinearMap hi y) :
    constructedQuotientLinearMap lo x = constructedQuotientLinearMap lo y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply norm_eq_zero.mp
  have hh := dominatedQuotient_norm lo hi h (x-y)
  have hh0 : ‖constructedQuotientLinearMap lo (x-y)‖ ≤ 0 := by
    simpa only [map_sub,he,sub_self,norm_zero] using hh
  exact le_antisymm hh0 (norm_nonneg _)

def quotientOrderMap (x : constructedNullQuotient hi) : constructedNullQuotient lo :=
  constructedQuotientLinearMap lo (Classical.choose (constructedQuotientLinearMap_surjective hi x))

include h in
theorem quotientOrderMap_core (x : E) :
    quotientOrderMap lo hi (constructedQuotientLinearMap hi x) = constructedQuotientLinearMap lo x := by
  apply dominatedQuotient_equal lo hi h
  exact Classical.choose_spec (constructedQuotientLinearMap_surjective hi _)

def quotientOrderLinear : constructedNullQuotient hi →ₗ[ℝ] constructedNullQuotient lo where
  toFun := quotientOrderMap lo hi
  map_add' x y := by
    obtain ⟨a,rfl⟩ := constructedQuotientLinearMap_surjective hi x
    obtain ⟨b,rfl⟩ := constructedQuotientLinearMap_surjective hi y
    rw [← map_add,quotientOrderMap_core lo hi h,quotientOrderMap_core lo hi h,quotientOrderMap_core lo hi h,map_add]
  map_smul' c x := by
    obtain ⟨a,rfl⟩ := constructedQuotientLinearMap_surjective hi x
    rw [← map_smul,quotientOrderMap_core lo hi h,quotientOrderMap_core lo hi h,map_smul]
    rfl

def quotientOrderCLM : constructedNullQuotient hi →L[ℝ] constructedNullQuotient lo :=
  (quotientOrderLinear lo hi h).mkContinuous 1 (by
    intro x
    obtain ⟨a,rfl⟩ := constructedQuotientLinearMap_surjective hi x
    change ‖quotientOrderMap lo hi (constructedQuotientLinearMap hi a)‖ ≤ _
    rw [quotientOrderMap_core lo hi h,one_mul]
    exact dominatedQuotient_norm lo hi h a)

theorem quotientOrderCLM_core (x : E) :
    quotientOrderCLM lo hi h (constructedQuotientLinearMap hi x) = constructedQuotientLinearMap lo x :=
  quotientOrderMap_core lo hi h x

def quotientCompletedInsertion (form : PreInnerProductSpace.Core ℝ E) :
    constructedNullQuotient form →L[ℝ] completedCore form :=
  ({ toFun := fun x => (x : UniformSpace.Completion (constructedNullQuotient form))
     map_add' := fun x y => UniformSpace.Completion.coe_add x y
     map_smul' := fun c x => UniformSpace.Completion.coe_smul c x } :
     constructedNullQuotient form →ₗ[ℝ] completedCore form).mkContinuous 1 (by
       intro x
       change ‖(x : UniformSpace.Completion (constructedNullQuotient form))‖ ≤ 1*‖x‖
       rw [UniformSpace.Completion.norm_coe,one_mul])

/-- Continuous extension of literal core identity between the computed
null-quotient completions. The dominance premise is discharged by the actual
native integral theorem, never a desired domain or injectivity assertion. -/
def completionOrderMap : completedCore hi →L[ℝ] completedCore lo :=
  ((quotientCompletedInsertion lo).comp (quotientOrderCLM lo hi h)).fromCompletion

theorem completionOrderMap_core (x : E) :
    completionOrderMap lo hi h (coreInsertion hi x) = coreInsertion lo x := by
  change ((quotientCompletedInsertion lo).comp (quotientOrderCLM lo hi h)).fromCompletion
    ((constructedQuotientLinearMap hi x : constructedNullQuotient hi) :
      UniformSpace.Completion (constructedNullQuotient hi)) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  change (quotientOrderCLM lo hi h (constructedQuotientLinearMap hi x) :
    UniformSpace.Completion (constructedNullQuotient lo)) = _
  rw [quotientOrderCLM_core]
  rfl

theorem completionOrderMap_contraction (x : completedCore hi) : ‖completionOrderMap lo hi h x‖ ≤ ‖x‖ := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_le (completionOrderMap lo hi h).continuous.norm continuous_norm
  · intro x
    obtain ⟨a,rfl⟩ := constructedQuotientLinearMap_surjective hi x
    change ‖completionOrderMap lo hi h (coreInsertion hi a)‖ ≤ ‖coreInsertion hi a‖
    rw [completionOrderMap_core]
    have hh := h a
    rw [← coreInsertion_norm_sq lo,← coreInsertion_norm_sq hi] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh


end NativeSobolevInclusions
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.quotientOrderCLM_core
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.completionOrderMap_core
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevInclusions.completionOrderMap_contraction
